import Invariance.Mossel.Relaxed.HeadInfluence
import Invariance.Mossel.Relaxed.PairAveraging

/-!
# Head-coordinate averaging for the relaxed Majority Is Stablest bound

This file combines the fiberwise pair-averaging estimate of
`Invariance.Mossel.Relaxed.PairAveraging` with the coefficient Parseval identity: the head-fiber
influence `pairTensorHeadLeftInfluence` (a fiber variance) equals the coefficient influence of
the head coordinate. The result is the head-coordinate one-step estimate in the averaging
argument for the relaxed Majority Is Stablest bound (Mossel's Proposition 1.15), stated for the
coefficient models `pairLeftSourceModel`, `pairRightSourceModel`.
-/

namespace Invariance.Mossel


open Mossel.FiniteProbabilityMass
open scoped BigOperators
open Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {m n : ℕ}

/-- The left head-fiber influence (the base average of the head-fiber variance) equals the
coefficient influence of coordinate `0` of `f`. -/
theorem pairTensorHeadLeftInfluence_eq_pairLeftSourceModel_influence_zero
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (f : NonemptyTensorPowerType X (n + 1) → ℝ) :
    pairTensorHeadLeftInfluence
        (PXY 0)
        (pairTensorPrefixMass (fun i : ℕ => PXY (i + 1)) n)
        f
      =
    (pairLeftSourceModel EX (n + 1) f).influence 0 := by
  let PtailPair : FiniteProbabilityMass
      (NonemptyTensorPowerType X n × NonemptyTensorPowerType Y n) :=
    pairTensorPrefixMass (fun i : ℕ => PXY (i + 1)) n
  let PtailLeft : FiniteProbabilityMass (NonemptyTensorPowerType X n) :=
    tensorPrefixMass (fun i : ℕ => paperLeftMarginalSeq PXY (i + 1)) n
  have hpair_to_left :
      coordinateInfluence PtailPair (marginalLeft (PXY 0))
          (fun z : (NonemptyTensorPowerType X n × NonemptyTensorPowerType Y n) × X =>
            f (z.2, z.1.1))
        =
      coordinateInfluence (marginalLeft PtailPair) (marginalLeft (PXY 0))
          (fun z : NonemptyTensorPowerType X n × X => f (z.2, z.1)) := by
    unfold coordinateInfluence
    rw [marginalLeft_avg]
    rfl
  have htail_marginal :
      coordinateInfluence (marginalLeft PtailPair) (marginalLeft (PXY 0))
          (fun z : NonemptyTensorPowerType X n × X => f (z.2, z.1))
        =
      coordinateInfluence PtailLeft (marginalLeft (PXY 0))
          (fun z : NonemptyTensorPowerType X n × X => f (z.2, z.1)) := by
    unfold coordinateInfluence
    rw [pairTensorPrefixMass_marginalLeft_avg_eq_tensorPrefixMass]
    rfl
  have hcoeff :
      coordinateInfluence PtailLeft (marginalLeft (PXY 0))
          (fun z : NonemptyTensorPowerType X n × X => f (z.2, z.1))
        =
      (pairLeftSourceModel EX (n + 1) f).influence 0 := by
    simpa [pairLeftSourceModel, paperLeftMarginalSeq, PtailLeft] using
      coordinateInfluence_head_eq_prefixCoefficientModel_influence
        (Pseq := paperLeftMarginalSeq PXY) EX f
  calc
    pairTensorHeadLeftInfluence
        (PXY 0)
        (pairTensorPrefixMass (fun i : ℕ => PXY (i + 1)) n)
        f
        =
      coordinateInfluence PtailPair (marginalLeft (PXY 0))
          (fun z : (NonemptyTensorPowerType X n × NonemptyTensorPowerType Y n) × X =>
            f (z.2, z.1.1)) := by
        rfl
    _ =
      coordinateInfluence (marginalLeft PtailPair) (marginalLeft (PXY 0))
          (fun z : NonemptyTensorPowerType X n × X => f (z.2, z.1)) :=
        hpair_to_left
    _ =
      coordinateInfluence PtailLeft (marginalLeft (PXY 0))
          (fun z : NonemptyTensorPowerType X n × X => f (z.2, z.1)) :=
        htail_marginal
    _ = (pairLeftSourceModel EX (n + 1) f).influence 0 := hcoeff

/-- The right head-fiber influence (the base average of the head-fiber variance) equals the
coefficient influence of coordinate `0` of `g`. -/
theorem pairTensorHeadRightInfluence_eq_pairRightSourceModel_influence_zero
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    (g : NonemptyTensorPowerType Y (n + 1) → ℝ) :
    pairTensorHeadRightInfluence
        (PXY 0)
        (pairTensorPrefixMass (fun i : ℕ => PXY (i + 1)) n)
        g
      =
    (pairRightSourceModel EY (n + 1) g).influence 0 := by
  let PtailPair : FiniteProbabilityMass
      (NonemptyTensorPowerType X n × NonemptyTensorPowerType Y n) :=
    pairTensorPrefixMass (fun i : ℕ => PXY (i + 1)) n
  let PtailRight : FiniteProbabilityMass (NonemptyTensorPowerType Y n) :=
    tensorPrefixMass (fun i : ℕ => paperRightMarginalSeq PXY (i + 1)) n
  have hpair_to_right :
      coordinateInfluence PtailPair (marginalRight (PXY 0))
          (fun z : (NonemptyTensorPowerType X n × NonemptyTensorPowerType Y n) × Y =>
            g (z.2, z.1.2))
        =
      coordinateInfluence (marginalRight PtailPair) (marginalRight (PXY 0))
          (fun z : NonemptyTensorPowerType Y n × Y => g (z.2, z.1)) := by
    unfold coordinateInfluence
    rw [marginalRight_avg]
    rfl
  have htail_marginal :
      coordinateInfluence (marginalRight PtailPair) (marginalRight (PXY 0))
          (fun z : NonemptyTensorPowerType Y n × Y => g (z.2, z.1))
        =
      coordinateInfluence PtailRight (marginalRight (PXY 0))
          (fun z : NonemptyTensorPowerType Y n × Y => g (z.2, z.1)) := by
    unfold coordinateInfluence
    rw [pairTensorPrefixMass_marginalRight_avg_eq_tensorPrefixMass]
    rfl
  have hcoeff :
      coordinateInfluence PtailRight (marginalRight (PXY 0))
          (fun z : NonemptyTensorPowerType Y n × Y => g (z.2, z.1))
        =
      (pairRightSourceModel EY (n + 1) g).influence 0 := by
    simpa [pairRightSourceModel, paperRightMarginalSeq, PtailRight] using
      coordinateInfluence_head_eq_prefixCoefficientModel_influence
        (Pseq := paperRightMarginalSeq PXY) EY g
  calc
    pairTensorHeadRightInfluence
        (PXY 0)
        (pairTensorPrefixMass (fun i : ℕ => PXY (i + 1)) n)
        g
        =
      coordinateInfluence PtailPair (marginalRight (PXY 0))
          (fun z : (NonemptyTensorPowerType X n × NonemptyTensorPowerType Y n) × Y =>
            g (z.2, z.1.2)) := by
        rfl
    _ =
      coordinateInfluence (marginalRight PtailPair) (marginalRight (PXY 0))
          (fun z : NonemptyTensorPowerType Y n × Y => g (z.2, z.1)) :=
        hpair_to_right
    _ =
      coordinateInfluence PtailRight (marginalRight (PXY 0))
          (fun z : NonemptyTensorPowerType Y n × Y => g (z.2, z.1)) :=
        htail_marginal
    _ = (pairRightSourceModel EY (n + 1) g).influence 0 := hcoeff

/--
Head-coordinate averaging estimate: if `f, g` are `[0,1]`-valued and the smaller of their two
coefficient influences at coordinate `0` is at most `η`, then averaging the head coordinate in
both functions changes `E[f g]` by at most `√η`.
-/
theorem abs_pairAvg_mistPaperPairSource_sub_headAverage_le_sqrt_of_minInfluence
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    (f : NonemptyTensorPowerType X (n + 1) → ℝ)
    (g : NonemptyTensorPowerType Y (n + 1) → ℝ)
    (hfg : PairFunctionsMemIccLeftRight f g)
    {η : ℝ}
    (hmin :
      min
          ((pairLeftSourceModel EX (n + 1) f).influence 0)
          ((pairRightSourceModel EY (n + 1) g).influence 0)
        ≤ η) :
    |pairAvg (mistPaperPairSource PXY (n + 1)) f g -
      pairAvg (mistPaperPairSource PXY (n + 1))
        (tensorPrefixHeadAverage (paperLeftMarginalSeq PXY 0) f)
        (tensorPrefixHeadAverage (paperRightMarginalSeq PXY 0) g)|
      ≤ Real.sqrt η := by
  let Ptail : FiniteProbabilityMass
      (NonemptyTensorPowerType X n × NonemptyTensorPowerType Y n) :=
    pairTensorPrefixMass (fun i : ℕ => PXY (i + 1)) n
  have hleft :=
    pairTensorHeadLeftInfluence_eq_pairLeftSourceModel_influence_zero
      PXY EX f
  have hright :=
    pairTensorHeadRightInfluence_eq_pairRightSourceModel_influence_zero
      PXY EY g
  have hmin_head :
      min
          (pairTensorHeadLeftInfluence (PXY 0) Ptail f)
          (pairTensorHeadRightInfluence (PXY 0) Ptail g)
        ≤ η := by
    rw [hleft, hright]
    exact hmin
  have hhead :=
    abs_pairAvg_pairTensorMass_sub_headAverage_le_sqrt_of_minInfluence
      (PXY 0) Ptail f g hfg.1 hfg.2 hmin_head
  change
    |pairAvg (pairTensorMass (PXY 0) Ptail) f g -
      pairAvg (pairTensorMass (PXY 0) Ptail)
        (pairTensorHeadLeftAverage (PXY 0) f)
        (pairTensorHeadRightAverage (PXY 0) g)| ≤ Real.sqrt η
  exact hhead

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
