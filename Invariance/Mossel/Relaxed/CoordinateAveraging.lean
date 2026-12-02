import Invariance.Mossel.Relaxed.HeadAveraging
import Invariance.Mossel.TensorPrefix.PairPermutation
import Invariance.Mossel.TensorPrefix.CoefficientPermutation

/-!
# Averaging an arbitrary coordinate

The head-coordinate averaging estimate applies to any coordinate of a finite product: permute
that coordinate to the head, apply the head estimate, and transport `E[f g]` back to the original
product of correlated spaces. This file defines the resulting average
`tensorPrefixPermutedHeadAverage` and proves the `√η` estimate for it, with the influence
hypothesis stated either after the permutation or on the original coefficient models.
-/

namespace Invariance.Mossel


open Mossel.FiniteProbabilityMass
open scoped BigOperators
open Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {m n : ℕ}

/--
The function `f` with one coordinate averaged out under `Phead`: reindex by the coordinate
permutation `π`, average the head coordinate, and reindex back. The averaged coordinate is
`π.symm 0` in the original indexing.
-/
def tensorPrefixPermutedHeadAverage
    (π : Equiv.Perm (Fin ((n + 1) + 1)))
    (Phead : FiniteProbabilityMass X)
    (f : NonemptyTensorPowerType X (n + 1) → ℝ) :
    NonemptyTensorPowerType X (n + 1) → ℝ :=
  fun x =>
    tensorPrefixHeadAverage Phead
      (fun y : NonemptyTensorPowerType X (n + 1) =>
        f (tensorPrefixPermEquiv (X := X) (n := n + 1) π y))
      ((tensorPrefixPermEquiv (X := X) (n := n + 1) π).symm x)

/--
Arbitrary-coordinate averaging estimate with an explicit coordinate permutation `π`: if `f, g`
are `[0,1]`-valued and, after reindexing by `π`, the smaller of their two head-coordinate
influences (computed in the permuted ensembles `EXπ`, `EYπ`) is at most `η`, then averaging the
coordinate `π.symm 0` in both functions changes `E[f g]` by at most `√η`.
-/
theorem abs_pairAvg_mistPaperPairSource_sub_permutedHeadAverage_le_sqrt_of_minInfluence
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (π : Equiv.Perm (Fin ((n + 1) + 1)))
    (EXπ : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq
          (tensorPrefixPermuteProb (X := X × Y) π PXY) i) m)
    (EYπ : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq
          (tensorPrefixPermuteProb (X := X × Y) π PXY) i) m)
    (f : NonemptyTensorPowerType X (n + 1) → ℝ)
    (g : NonemptyTensorPowerType Y (n + 1) → ℝ)
    (hfg : PairFunctionsMemIccLeftRight f g)
    {η : ℝ}
    (hmin :
      min
          ((pairLeftSourceModel EXπ (n + 1)
            (fun x : NonemptyTensorPowerType X (n + 1) =>
              f (tensorPrefixPermEquiv (X := X) (n := n + 1) π x))).influence 0)
          ((pairRightSourceModel EYπ (n + 1)
            (fun y : NonemptyTensorPowerType Y (n + 1) =>
              g (tensorPrefixPermEquiv (X := Y) (n := n + 1) π y))).influence 0)
        ≤ η) :
    |pairAvg (mistPaperPairSource PXY (n + 1)) f g -
      pairAvg (mistPaperPairSource PXY (n + 1))
        (tensorPrefixPermutedHeadAverage π
          (paperLeftMarginalSeq
            (tensorPrefixPermuteProb (X := X × Y) π PXY) 0) f)
        (tensorPrefixPermutedHeadAverage π
          (paperRightMarginalSeq
            (tensorPrefixPermuteProb (X := X × Y) π PXY) 0) g)|
      ≤ Real.sqrt η := by
  let PXYπ : ℕ → FiniteProbabilityMass (X × Y) :=
    tensorPrefixPermuteProb (X := X × Y) π PXY
  let eX := tensorPrefixPermEquiv (X := X) (n := n + 1) π
  let eY := tensorPrefixPermEquiv (X := Y) (n := n + 1) π
  let fπ : NonemptyTensorPowerType X (n + 1) → ℝ := fun x => f (eX x)
  let gπ : NonemptyTensorPowerType Y (n + 1) → ℝ := fun y => g (eY y)
  have hfgπ : PairFunctionsMemIccLeftRight fπ gπ := by
    constructor
    · intro x
      exact hfg.1 (eX x)
    · intro y
      exact hfg.2 (eY y)
  have hhead :=
    abs_pairAvg_mistPaperPairSource_sub_headAverage_le_sqrt_of_minInfluence
      PXYπ EXπ EYπ fπ gπ hfgπ
      (by simpa [PXYπ, fπ, gπ, eX, eY] using hmin)
  have hraw :
      pairAvg (mistPaperPairSource PXYπ (n + 1)) fπ gπ =
        pairAvg (mistPaperPairSource PXY (n + 1)) f g := by
    simpa [mistPaperPairSource, PXYπ, fπ, gπ, eX, eY] using
      pairAvg_pairTensorPrefixMass_permute
        (X := X) (Y := Y) (n := n + 1) π PXY fπ gπ
  have havg :
      pairAvg (mistPaperPairSource PXYπ (n + 1))
          (tensorPrefixHeadAverage (paperLeftMarginalSeq PXYπ 0) fπ)
          (tensorPrefixHeadAverage (paperRightMarginalSeq PXYπ 0) gπ)
        =
      pairAvg (mistPaperPairSource PXY (n + 1))
        (tensorPrefixPermutedHeadAverage π (paperLeftMarginalSeq PXYπ 0) f)
        (tensorPrefixPermutedHeadAverage π (paperRightMarginalSeq PXYπ 0) g) := by
    change
      pairAvg (mistPaperPairSource PXYπ (n + 1))
          (tensorPrefixHeadAverage (paperLeftMarginalSeq PXYπ 0) fπ)
          (tensorPrefixHeadAverage (paperRightMarginalSeq PXYπ 0) gπ)
        =
      pairAvg (mistPaperPairSource PXY (n + 1))
        (fun x =>
          tensorPrefixHeadAverage (paperLeftMarginalSeq PXYπ 0) fπ
            ((tensorPrefixPermEquiv (X := X) (n := n + 1) π).symm x))
        (fun y =>
          tensorPrefixHeadAverage (paperRightMarginalSeq PXYπ 0) gπ
            ((tensorPrefixPermEquiv (X := Y) (n := n + 1) π).symm y))
    simpa [mistPaperPairSource, PXYπ, fπ, gπ, eX, eY] using
      pairAvg_pairTensorPrefixMass_permute
        (X := X) (Y := Y) (n := n + 1) π PXY
        (tensorPrefixHeadAverage (paperLeftMarginalSeq PXYπ 0) fπ)
        (tensorPrefixHeadAverage (paperRightMarginalSeq PXYπ 0) gπ)
  rw [hraw, havg] at hhead
  simpa [PXYπ] using hhead

/--
The estimate of `abs_pairAvg_mistPaperPairSource_sub_permutedHeadAverage_le_sqrt_of_minInfluence`
with the influence hypothesis stated on the original coefficient models, at the original
coordinate `π.symm 0`; the permuted ensembles must have the permuted bases (`hbasisX`,
`hbasisY`).
-/
theorem abs_pairAvg_mistPaperPairSource_sub_permutedHeadAverage_le_sqrt_of_original_minInfluence
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (π : Equiv.Perm (Fin ((n + 1) + 1)))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    (EXπ : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq
          (tensorPrefixPermuteProb (X := X × Y) π PXY) i) m)
    (EYπ : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq
          (tensorPrefixPermuteProb (X := X × Y) π PXY) i) m)
    (hbasisX :
      ∀ i : Fin ((n + 1) + 1), ∀ a : Fin (m + 1), ∀ x : X,
        (EXπ i).ensemble.basis a x =
          (EX (π.symm i)).ensemble.basis a x)
    (hbasisY :
      ∀ i : Fin ((n + 1) + 1), ∀ a : Fin (m + 1), ∀ y : Y,
        (EYπ i).ensemble.basis a y =
          (EY (π.symm i)).ensemble.basis a y)
    (f : NonemptyTensorPowerType X (n + 1) → ℝ)
    (g : NonemptyTensorPowerType Y (n + 1) → ℝ)
    (hfg : PairFunctionsMemIccLeftRight f g)
    {η : ℝ}
    (hmin :
      min
          ((pairLeftSourceModel EX (n + 1) f).influence (π.symm 0))
          ((pairRightSourceModel EY (n + 1) g).influence (π.symm 0))
        ≤ η) :
    |pairAvg (mistPaperPairSource PXY (n + 1)) f g -
      pairAvg (mistPaperPairSource PXY (n + 1))
        (tensorPrefixPermutedHeadAverage π
          (paperLeftMarginalSeq
            (tensorPrefixPermuteProb (X := X × Y) π PXY) 0) f)
        (tensorPrefixPermutedHeadAverage π
          (paperRightMarginalSeq
            (tensorPrefixPermuteProb (X := X × Y) π PXY) 0) g)|
      ≤ Real.sqrt η := by
  let PXYπ : ℕ → FiniteProbabilityMass (X × Y) :=
    tensorPrefixPermuteProb (X := X × Y) π PXY
  let fπ : NonemptyTensorPowerType X (n + 1) → ℝ :=
    fun x => f (tensorPrefixPermEquiv (X := X) (n := n + 1) π x)
  let gπ : NonemptyTensorPowerType Y (n + 1) → ℝ :=
    fun y => g (tensorPrefixPermEquiv (X := Y) (n := n + 1) π y)
  have hleft :
      ((pairLeftSourceModel EXπ (n + 1) fπ).influence 0)
        =
      ((pairLeftSourceModel EX (n + 1) f).influence (π.symm 0)) := by
    simpa [pairLeftSourceModel, fπ, PXYπ] using
      influence_prefixCoefficientModel_permutedEndpoint_zero
        (Pperm := paperLeftMarginalSeq PXYπ)
        (Porig := paperLeftMarginalSeq PXY)
        EXπ EX π hbasisX f
  have hright :
      ((pairRightSourceModel EYπ (n + 1) gπ).influence 0)
        =
      ((pairRightSourceModel EY (n + 1) g).influence (π.symm 0)) := by
    simpa [pairRightSourceModel, gπ, PXYπ] using
      influence_prefixCoefficientModel_permutedEndpoint_zero
        (Pperm := paperRightMarginalSeq PXYπ)
        (Porig := paperRightMarginalSeq PXY)
        EYπ EY π hbasisY g
  have hminπ :
      min
          ((pairLeftSourceModel EXπ (n + 1)
            (fun x : NonemptyTensorPowerType X (n + 1) =>
              f (tensorPrefixPermEquiv (X := X) (n := n + 1) π x))).influence 0)
          ((pairRightSourceModel EYπ (n + 1)
            (fun y : NonemptyTensorPowerType Y (n + 1) =>
              g (tensorPrefixPermEquiv (X := Y) (n := n + 1) π y))).influence 0)
        ≤ η := by
    change
      min
          ((pairLeftSourceModel EXπ (n + 1) fπ).influence 0)
          ((pairRightSourceModel EYπ (n + 1) gπ).influence 0)
        ≤ η
    rw [hleft, hright]
    exact hmin
  exact
    abs_pairAvg_mistPaperPairSource_sub_permutedHeadAverage_le_sqrt_of_minInfluence
      PXY π EXπ EYπ f g hfg hminπ

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
