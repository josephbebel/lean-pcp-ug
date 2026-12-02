import Invariance.Mossel.Relaxed.PositivePrefix
import Invariance.Mossel.MIST.FinitePrefixVariance

/-!
# Quantitative relaxed Majority Is Stablest for every product length

This file constructs `QuantitativeRelaxedMISTNoCommonBound.of_allLow`: the quantitative relaxed
Majority Is Stablest (MIST) bound of Mossel's Proposition 1.15 for products of every length,
from a quantitative all-low MIST bound. Products with at least two coordinates are handled by
the averaging theorem `RelaxedMISTPositivePrefixBound.exists_of_allLow`. The remaining case is a
single coordinate (`N = 0`): there the no-common hypothesis makes one of the two functions have
small variance, and the finite covariance bound compares `E[f g]` with `E f * E g ≤
stabThrMax₂ r (E f) (E g)`.
-/

namespace Invariance.Mossel


open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble

variable {α ρ r : ℝ}
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {m : ℕ}

/--
For a single coordinate and a degree cutoff `L ≥ 1`, the variance of `f` under the left
marginal is at most its degree-`L` block influence.
-/
theorem mistPaperLeftVariance_le_single_blockInfluence_zero
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    {L : ℕ} (hL : 1 ≤ L)
    (f : NonemptyTensorPowerType X 0 → ℝ) :
    FiniteProbabilityMass.variance
        (FiniteProbabilityMass.marginalLeft (mistPaperPairSource PXY 0)) f
      ≤
    mistPaperLeftBlockInfluence PXY EX 0 L f 0 := by
  have hmodel :
      (pairLeftSourceModel EX 0 f).variance
        ≤
      (pairLeftSourceModel EX 0 f).lowDegreeInfluence L 0 := by
    have hsum :=
      (pairLeftSourceModel EX 0 f).variance_le_sum_lowDegreeInfluence_of_fullCutoff
        (d := L) hL
    simpa using hsum
  calc
    FiniteProbabilityMass.variance
        (FiniteProbabilityMass.marginalLeft (mistPaperPairSource PXY 0)) f
        =
      FiniteProbabilityMass.variance
        (FiniteProbabilityMass.tensorPrefixMass
          (paperLeftMarginalSeq PXY) 0) f := by
        change
          FiniteProbabilityMass.variance
              (FiniteProbabilityMass.marginalLeft
                (FiniteProbabilityMass.pairTensorPrefixMass PXY 0)) f
            =
          FiniteProbabilityMass.variance
              (FiniteProbabilityMass.tensorPrefixMass
                (fun i => FiniteProbabilityMass.marginalLeft (PXY i)) 0) f
        simpa [mistPaperPairSource, paperLeftMarginalSeq] using
          FiniteProbabilityMass.pairTensorPrefixMass_marginalLeft_variance_eq_tensorPrefixMass
            PXY 0 f
    _ = (pairLeftSourceModel EX 0 f).variance := by
        simpa [pairLeftSourceModel, paperLeftMarginalSeq] using
          (prefixCoefficientModel_variance_eq_finiteVariance EX 0 f).symm
    _ ≤ (pairLeftSourceModel EX 0 f).lowDegreeInfluence L 0 := hmodel
    _ = mistPaperLeftBlockInfluence PXY EX 0 L f 0 := rfl

/--
For a single coordinate and a degree cutoff `L ≥ 1`, the variance of `g` under the right
marginal is at most its degree-`L` block influence.
-/
theorem mistPaperRightVariance_le_single_blockInfluence_zero
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    {L : ℕ} (hL : 1 ≤ L)
    (g : NonemptyTensorPowerType Y 0 → ℝ) :
    FiniteProbabilityMass.variance
        (FiniteProbabilityMass.marginalRight (mistPaperPairSource PXY 0)) g
      ≤
    mistPaperRightBlockInfluence PXY EY 0 L g 0 := by
  have hmodel :
      (pairRightSourceModel EY 0 g).variance
        ≤
      (pairRightSourceModel EY 0 g).lowDegreeInfluence L 0 := by
    have hsum :=
      (pairRightSourceModel EY 0 g).variance_le_sum_lowDegreeInfluence_of_fullCutoff
        (d := L) hL
    simpa using hsum
  calc
    FiniteProbabilityMass.variance
        (FiniteProbabilityMass.marginalRight (mistPaperPairSource PXY 0)) g
        =
      FiniteProbabilityMass.variance
        (FiniteProbabilityMass.tensorPrefixMass
          (paperRightMarginalSeq PXY) 0) g := by
        change
          FiniteProbabilityMass.variance
              (FiniteProbabilityMass.marginalRight
                (FiniteProbabilityMass.pairTensorPrefixMass PXY 0)) g
            =
          FiniteProbabilityMass.variance
              (FiniteProbabilityMass.tensorPrefixMass
                (fun i => FiniteProbabilityMass.marginalRight (PXY i)) 0) g
        simpa [mistPaperPairSource, paperRightMarginalSeq] using
          FiniteProbabilityMass.pairTensorPrefixMass_marginalRight_variance_eq_tensorPrefixMass
            PXY 0 g
    _ = (pairRightSourceModel EY 0 g).variance := by
        simpa [pairRightSourceModel, paperRightMarginalSeq] using
          (prefixCoefficientModel_variance_eq_finiteVariance EY 0 g).symm
    _ ≤ (pairRightSourceModel EY 0 g).lowDegreeInfluence L 0 := hmodel
    _ = mistPaperRightBlockInfluence PXY EY 0 L g 0 := rfl

theorem finiteVariance_le_one_of_mem_Icc
    {Ω : Type} [Fintype Ω] (prob : FiniteProbabilityMass Ω)
    (f : Ω → ℝ) (hf : ∀ x : Ω, 0 ≤ f x ∧ f x ≤ 1) :
    FiniteProbabilityMass.variance prob f ≤ 1 := by
  have hvar :
      FiniteProbabilityMass.variance prob f
        ≤ (prob.avg f - 0) * (1 - prob.avg f) := by
    exact FiniteProbabilityMass.variance_le_range_product
      prob f (lo := 0) (hi := 1) (fun x => (hf x).1) (fun x => (hf x).2)
  have havg : 0 ≤ prob.avg f ∧ prob.avg f ≤ 1 :=
    FiniteProbabilityMass.avg_mem_Icc prob f hf
  have hprod : (prob.avg f - 0) * (1 - prob.avg f) ≤ 1 := by
    nlinarith
  exact hvar.trans hprod

theorem sqrt_le_of_le_sq_of_nonneg {θ ε : ℝ}
    (hθ : θ ≤ ε ^ (2 : ℕ)) (hε : 0 ≤ ε) :
    Real.sqrt θ ≤ ε := by
  calc
    Real.sqrt θ ≤ Real.sqrt (ε ^ (2 : ℕ)) := Real.sqrt_le_sqrt hθ
    _ = |ε| := by
        simpa [pow_two] using (Real.sqrt_sq_eq_abs ε)
    _ = ε := abs_of_nonneg hε

theorem abs_covariance_zeroPrefix_le_of_left_blockInfluence_le
    (D : QuantitativeMISTProductSource (X := X) (Y := Y) (m := m) α ρ)
    {L : ℕ} {θ ε : ℝ}
    (hL : 1 ≤ L) (hθ : θ ≤ ε ^ (2 : ℕ)) (hε : 0 ≤ ε)
    {f : NonemptyTensorPowerType X 0 → ℝ}
    {g : NonemptyTensorPowerType Y 0 → ℝ}
    (hfg : PairFunctionsMemIccLeftRight f g)
    (hleft :
      mistPaperLeftBlockInfluence D.PXY D.EX 0 L f 0 ≤ θ) :
    |FiniteProbabilityMass.pairAvg (mistPaperPairSource D.PXY 0) f g -
      (FiniteProbabilityMass.marginalLeft (mistPaperPairSource D.PXY 0)).avg f *
        (FiniteProbabilityMass.marginalRight (mistPaperPairSource D.PXY 0)).avg g|
      ≤ ε := by
  let p := mistPaperPairSource D.PXY 0
  have hleftVar :
      FiniteProbabilityMass.variance (FiniteProbabilityMass.marginalLeft p) f
        ≤ θ := by
    exact
      (mistPaperLeftVariance_le_single_blockInfluence_zero
        D.PXY D.EX hL f).trans hleft
  have hrightVar :
      FiniteProbabilityMass.variance (FiniteProbabilityMass.marginalRight p) g
        ≤ 1 := by
    exact finiteVariance_le_one_of_mem_Icc
      (FiniteProbabilityMass.marginalRight p) g hfg.2
  have hcovBase :=
    FiniteProbabilityMass.abs_pairAvg_sub_marginal_avg_mul_le_sqrt_variance_mul_sqrt_variance
      p f g
  have hleftSqrt :
      Real.sqrt
          (FiniteProbabilityMass.variance (FiniteProbabilityMass.marginalLeft p) f)
        ≤ Real.sqrt θ :=
    Real.sqrt_le_sqrt hleftVar
  have hrightSqrt :
      Real.sqrt
          (FiniteProbabilityMass.variance (FiniteProbabilityMass.marginalRight p) g)
        ≤ Real.sqrt (1 : ℝ) :=
    Real.sqrt_le_sqrt hrightVar
  have hprod :
      Real.sqrt
          (FiniteProbabilityMass.variance (FiniteProbabilityMass.marginalLeft p) f) *
        Real.sqrt
          (FiniteProbabilityMass.variance (FiniteProbabilityMass.marginalRight p) g)
        ≤ Real.sqrt θ := by
    calc
      Real.sqrt
          (FiniteProbabilityMass.variance (FiniteProbabilityMass.marginalLeft p) f) *
        Real.sqrt
          (FiniteProbabilityMass.variance (FiniteProbabilityMass.marginalRight p) g)
          ≤ Real.sqrt θ * Real.sqrt (1 : ℝ) := by
          exact mul_le_mul hleftSqrt hrightSqrt
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt θ := by simp
  calc
    |FiniteProbabilityMass.pairAvg p f g -
      (FiniteProbabilityMass.marginalLeft p).avg f *
        (FiniteProbabilityMass.marginalRight p).avg g|
        ≤
      Real.sqrt
          (FiniteProbabilityMass.variance (FiniteProbabilityMass.marginalLeft p) f) *
        Real.sqrt
          (FiniteProbabilityMass.variance (FiniteProbabilityMass.marginalRight p) g) :=
        hcovBase
    _ ≤ Real.sqrt θ := hprod
    _ ≤ ε := sqrt_le_of_le_sq_of_nonneg hθ hε

theorem abs_covariance_zeroPrefix_le_of_right_blockInfluence_le
    (D : QuantitativeMISTProductSource (X := X) (Y := Y) (m := m) α ρ)
    {L : ℕ} {θ ε : ℝ}
    (hL : 1 ≤ L) (hθ : θ ≤ ε ^ (2 : ℕ)) (hε : 0 ≤ ε)
    {f : NonemptyTensorPowerType X 0 → ℝ}
    {g : NonemptyTensorPowerType Y 0 → ℝ}
    (hfg : PairFunctionsMemIccLeftRight f g)
    (hright :
      mistPaperRightBlockInfluence D.PXY D.EY 0 L g 0 ≤ θ) :
    |FiniteProbabilityMass.pairAvg (mistPaperPairSource D.PXY 0) f g -
      (FiniteProbabilityMass.marginalLeft (mistPaperPairSource D.PXY 0)).avg f *
        (FiniteProbabilityMass.marginalRight (mistPaperPairSource D.PXY 0)).avg g|
      ≤ ε := by
  let p := mistPaperPairSource D.PXY 0
  have hrightVar :
      FiniteProbabilityMass.variance (FiniteProbabilityMass.marginalRight p) g
        ≤ θ := by
    exact
      (mistPaperRightVariance_le_single_blockInfluence_zero
        D.PXY D.EY hL g).trans hright
  have hleftVar :
      FiniteProbabilityMass.variance (FiniteProbabilityMass.marginalLeft p) f
        ≤ 1 := by
    exact finiteVariance_le_one_of_mem_Icc
      (FiniteProbabilityMass.marginalLeft p) f hfg.1
  have hcovBase :=
    FiniteProbabilityMass.abs_pairAvg_sub_marginal_avg_mul_le_sqrt_variance_mul_sqrt_variance
      p f g
  have hleftSqrt :
      Real.sqrt
          (FiniteProbabilityMass.variance (FiniteProbabilityMass.marginalLeft p) f)
        ≤ Real.sqrt (1 : ℝ) :=
    Real.sqrt_le_sqrt hleftVar
  have hrightSqrt :
      Real.sqrt
          (FiniteProbabilityMass.variance (FiniteProbabilityMass.marginalRight p) g)
        ≤ Real.sqrt θ :=
    Real.sqrt_le_sqrt hrightVar
  have hprod :
      Real.sqrt
          (FiniteProbabilityMass.variance (FiniteProbabilityMass.marginalLeft p) f) *
        Real.sqrt
          (FiniteProbabilityMass.variance (FiniteProbabilityMass.marginalRight p) g)
        ≤ Real.sqrt θ := by
    calc
      Real.sqrt
          (FiniteProbabilityMass.variance (FiniteProbabilityMass.marginalLeft p) f) *
        Real.sqrt
          (FiniteProbabilityMass.variance (FiniteProbabilityMass.marginalRight p) g)
          ≤ Real.sqrt (1 : ℝ) * Real.sqrt θ := by
          exact mul_le_mul hleftSqrt hrightSqrt
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt θ := by simp
  calc
    |FiniteProbabilityMass.pairAvg p f g -
      (FiniteProbabilityMass.marginalLeft p).avg f *
        (FiniteProbabilityMass.marginalRight p).avg g|
        ≤
      Real.sqrt
          (FiniteProbabilityMass.variance (FiniteProbabilityMass.marginalLeft p) f) *
        Real.sqrt
          (FiniteProbabilityMass.variance (FiniteProbabilityMass.marginalRight p) g) :=
        hcovBase
    _ ≤ Real.sqrt θ := hprod
    _ ≤ ε := sqrt_le_of_le_sq_of_nonneg hθ hε

/-- The relaxed MIST bound for a single coordinate: if `0 < r < 1`, `L ≥ 1`, `θ ≤ ε²`, `ε ≥ 0`,
and the `[0,1]`-valued `f, g` satisfy the degree-`L` no-common condition with threshold `θ`,
then `E[f g] ≤ stabThrMax₂ r (E f) (E g) + ε`. -/
theorem pairAvg_le_stab_add_of_relaxedMIST_zeroPrefix
    (D : QuantitativeMISTProductSource (X := X) (Y := Y) (m := m) α ρ)
    {L : ℕ} {θ ε : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1)
    (hL : 1 ≤ L) (hθ : θ ≤ ε ^ (2 : ℕ)) (hε : 0 ≤ ε)
    {f : NonemptyTensorPowerType X 0 → ℝ}
    {g : NonemptyTensorPowerType Y 0 → ℝ}
    (hfg : PairFunctionsMemIccLeftRight f g)
    (hnoCommon : MistPaperBlockNoCommon D.PXY D.EX D.EY 0 L f g θ) :
    MistPaperPairAvgStabUpperCtx D 0 r ε f g := by
  let p := mistPaperPairSource D.PXY 0
  let μ := (FiniteProbabilityMass.marginalLeft p).avg f
  let ν := (FiniteProbabilityMass.marginalRight p).avg g
  have hmin := hnoCommon (0 : Fin (0 + 1))
  have hcovε :
      |FiniteProbabilityMass.pairAvg p f g - μ * ν| ≤ ε := by
    by_cases hleft :
        mistPaperLeftBlockInfluence D.PXY D.EX 0 L f 0 ≤ θ
    · simpa [p, μ, ν] using
        abs_covariance_zeroPrefix_le_of_left_blockInfluence_le
          (D := D) hL hθ hε hfg hleft
    · have hright :
          mistPaperRightBlockInfluence D.PXY D.EY 0 L g 0 ≤ θ := by
        by_contra hright_not
        have hleft_gt :
            θ < mistPaperLeftBlockInfluence D.PXY D.EX 0 L f 0 :=
          lt_of_not_ge hleft
        have hright_gt :
            θ < mistPaperRightBlockInfluence D.PXY D.EY 0 L g 0 :=
          lt_of_not_ge hright_not
        have hmin_gt :
            θ <
              min
                (mistPaperLeftBlockInfluence D.PXY D.EX 0 L f 0)
                (mistPaperRightBlockInfluence D.PXY D.EY 0 L g 0) :=
          lt_min hleft_gt hright_gt
        exact not_lt_of_ge hmin hmin_gt
      simpa [p, μ, ν] using
        abs_covariance_zeroPrefix_le_of_right_blockInfluence_le
          (D := D) hL hθ hε hfg hright
  have hμIcc : 0 ≤ μ ∧ μ ≤ 1 := by
    simpa [μ] using
      FiniteProbabilityMass.avg_mem_Icc
        (FiniteProbabilityMass.marginalLeft p) f hfg.1
  have hνIcc : 0 ≤ ν ∧ ν ≤ 1 := by
    simpa [ν] using
      FiniteProbabilityMass.avg_mem_Icc
        (FiniteProbabilityMass.marginalRight p) g hfg.2
  have hprod_le : μ * ν ≤ stabThrMax₂ r μ ν :=
    mul_le_stabThrMax₂_of_Icc_closed (le_of_lt hr0) hr1 hμIcc hνIcc
  have hcovUpper : FiniteProbabilityMass.pairAvg p f g ≤ μ * ν + ε := by
    have h := (abs_le.mp hcovε).2
    linarith
  dsimp [MistPaperPairAvgStabUpperCtx, MistPaperPairAvgStabUpper]
  linarith

variable (H : QuantitativeAllLowMISTBound α ρ r)

/-- The degree cutoff of `QuantitativeRelaxedMISTNoCommonBound.of_allLow` at error `ε > 0`: the
maximum of `1` and the degree of the bound chosen by
`RelaxedMISTPositivePrefixBound.exists_of_allLow` (and `1` when `ε ≤ 0`). -/
noncomputable def relaxedMISTAllPrefixDegree
    (hρr : ρ ≤ r) (hr0 : 0 < r) (hr1 : r < 1) (ε : ℝ) : ℕ :=
  if hε : 0 < ε then
    max
      (Classical.choose
        (RelaxedMISTPositivePrefixBound.exists_of_allLow
          H hε hρr hr0 hr1)).e
      1
  else
    1

/-- The no-common threshold of `QuantitativeRelaxedMISTNoCommonBound.of_allLow` at error `ε > 0`:
the minimum of `ε²` and the threshold of the bound chosen by
`RelaxedMISTPositivePrefixBound.exists_of_allLow` (and `1` when `ε ≤ 0`). -/
noncomputable def relaxedMISTAllPrefixTheta
    (hρr : ρ ≤ r) (hr0 : 0 < r) (hr1 : r < 1) (ε : ℝ) : ℝ :=
  if hε : 0 < ε then
    min
      (Classical.choose
        (RelaxedMISTPositivePrefixBound.exists_of_allLow
          H hε hρr hr0 hr1)).tau
      (ε ^ (2 : ℕ))
  else
    1

theorem relaxedMISTAllPrefixTheta_pos
    (hρr : ρ ≤ r) (hr0 : 0 < r) (hr1 : r < 1)
    {ε : ℝ} (hε : 0 < ε) :
    0 < relaxedMISTAllPrefixTheta H hρr hr0 hr1 ε := by
  unfold relaxedMISTAllPrefixTheta
  rw [dite_eq_left hε]
  exact lt_min
    (Classical.choose
      (RelaxedMISTPositivePrefixBound.exists_of_allLow
        H hε hρr hr0 hr1)).tau_pos
    (sq_pos_of_ne_zero (ne_of_gt hε))

theorem mistPaperBlockNoCommon_mono_degree_threshold
    {PXY : ℕ → FiniteProbabilityMass (X × Y)}
    {EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m}
    {EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m}
    {N Lsmall Lbig : ℕ} {θsmall θbig : ℝ}
    {f : NonemptyTensorPowerType X N → ℝ}
    {g : NonemptyTensorPowerType Y N → ℝ}
    (hL : Lsmall ≤ Lbig) (hθ : θsmall ≤ θbig)
    (hnoCommon : MistPaperBlockNoCommon PXY EX EY N Lbig f g θsmall) :
    MistPaperBlockNoCommon PXY EX EY N Lsmall f g θbig := by
  intro i
  have hleft :
      mistPaperLeftBlockInfluence PXY EX N Lsmall f i
        ≤ mistPaperLeftBlockInfluence PXY EX N Lbig f i := by
    exact (pairLeftSourceModel EX N f).lowDegreeInfluence_mono_degree hL i
  have hright :
      mistPaperRightBlockInfluence PXY EY N Lsmall g i
        ≤ mistPaperRightBlockInfluence PXY EY N Lbig g i := by
    exact (pairRightSourceModel EY N g).lowDegreeInfluence_mono_degree hL i
  exact (min_le_min hleft hright).trans ((hnoCommon i).trans hθ)

/--
The quantitative relaxed (no-common) MIST bound obtained from a quantitative all-low MIST bound,
for `ρ ≤ r` and `0 < r < 1`. Products with `N = n + 1` use the bound of
`RelaxedMISTPositivePrefixBound.exists_of_allLow`; a single coordinate (`N = 0`) uses
`pairAvg_le_stab_add_of_relaxedMIST_zeroPrefix`.
-/
def QuantitativeRelaxedMISTNoCommonBound.of_allLow
    (hρr : ρ ≤ r) (hr0 : 0 < r) (hr1 : r < 1) :
    QuantitativeRelaxedMISTNoCommonBound α ρ r where
  LBound := relaxedMISTAllPrefixDegree H hρr hr0 hr1
  theta := relaxedMISTAllPrefixTheta H hρr hr0 hr1
  theta_pos := relaxedMISTAllPrefixTheta_pos H hρr hr0 hr1
  bound := by
    intro ε hε X Y _instX _instY m PXY EX EY hatom hcorr N f g hfg hnoCommon
    let B : RelaxedMISTPositivePrefixBound H ε :=
      Classical.choose
        (RelaxedMISTPositivePrefixBound.exists_of_allLow
          H hε hρr hr0 hr1)
    let D : QuantitativeMISTProductSource (X := X) (Y := Y) (m := m) α ρ :=
      { PXY := PXY
        EX := EX
        EY := EY
        atom := hatom
        corr := hcorr }
    have hL_eq :
        relaxedMISTAllPrefixDegree H hρr hr0 hr1 ε = max B.e 1 := by
      simp [relaxedMISTAllPrefixDegree, hε, B]
    have hθ_eq :
        relaxedMISTAllPrefixTheta H hρr hr0 hr1 ε =
          min B.tau (ε ^ (2 : ℕ)) := by
      simp [relaxedMISTAllPrefixTheta, hε, B]
    have hθ_le_B :
        relaxedMISTAllPrefixTheta H hρr hr0 hr1 ε ≤ B.tau := by
      rw [hθ_eq]
      exact min_le_left _ _
    have hθ_le_sq :
        relaxedMISTAllPrefixTheta H hρr hr0 hr1 ε ≤ ε ^ (2 : ℕ) := by
      rw [hθ_eq]
      exact min_le_right _ _
    cases N with
    | zero =>
        have hL_one :
            1 ≤ relaxedMISTAllPrefixDegree H hρr hr0 hr1 ε := by
          rw [hL_eq]
          exact le_max_right _ _
        exact
          pairAvg_le_stab_add_of_relaxedMIST_zeroPrefix
            (D := D) hr0 hr1 hL_one hθ_le_sq hε.le hfg hnoCommon
    | succ n =>
        have hB_le_L :
            B.e ≤ relaxedMISTAllPrefixDegree H hρr hr0 hr1 ε := by
          rw [hL_eq]
          exact Nat.le_max_left _ _
        have hnoCommonB :
            MistPaperBlockNoCommon PXY EX EY (n + 1) B.e f g B.tau :=
          mistPaperBlockNoCommon_mono_degree_threshold
            (PXY := PXY) (EX := EX) (EY := EY)
            (N := n + 1) (Lsmall := B.e)
            (Lbig := relaxedMISTAllPrefixDegree H hρr hr0 hr1 ε)
            (θsmall := relaxedMISTAllPrefixTheta H hρr hr0 hr1 ε)
            (θbig := B.tau)
            hB_le_L hθ_le_B hnoCommon
        exact B.bound D f g hfg hnoCommonB

namespace UniformProductOverlapGrowthBounds

/--
Product-overlap growth bounds from a quantitative all-low MIST bound, through the relaxed bound
`QuantitativeRelaxedMISTNoCommonBound.of_allLow`; `κ_lower(ε)` is its threshold squared.
-/
def of_quantitativeAllLowMIST
    (hρr : ρ ≤ r) (hr0 : 0 < r) (hr1 : r < 1) :
    UniformProductOverlapGrowthBounds α ρ r :=
  (QuantitativeRelaxedMISTNoCommonBound.of_allLow
    H hρr hr0 hr1).uniformProductOverlapGrowthBounds

end UniformProductOverlapGrowthBounds

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
