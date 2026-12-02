import Invariance.Mossel.Relaxed.PermutedEnsembles

/-!
# Arbitrary-coordinate averaging with the canonical permuted ensembles

This file restates the coordinate-averaging estimate and the influence facts for
`tensorPrefixPermutedHeadAverage` (used in the proof of the relaxed Majority Is Stablest bound,
Mossel's Proposition 1.15) with the canonical permuted complete ensembles of
`Invariance.Mossel.Relaxed.PermutedEnsembles`, so that no permuted basis has to be supplied as
an argument.
-/

namespace Invariance.Mossel


open Mossel.FiniteProbabilityMass
open scoped BigOperators
open Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {m n : ℕ}

/-- If `f, g` are `[0,1]`-valued and the smaller of their two influences at coordinate `π.symm 0`
is at most `η`, then averaging out that coordinate in both functions changes `E[f g]` by at most
`√η`. -/
theorem abs_pairAvg_mistPaperPairSource_sub_permutedHeadAverage_canonical_le_sqrt
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (π : Equiv.Perm (Fin ((n + 1) + 1)))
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
  exact
    abs_pairAvg_mistPaperPairSource_sub_permutedHeadAverage_le_sqrt_of_original_minInfluence
      PXY π EX EY
      (mistPaperLeftPermutedCompleteEnsemble π PXY EX)
      (mistPaperRightPermutedCompleteEnsemble π PXY EY)
      (mistPaperLeftPermutedCompleteEnsemble_basis_fin π PXY EX)
      (mistPaperRightPermutedCompleteEnsemble_basis_fin π PXY EY)
      f g hfg hmin

/-- Left low-degree influence at the averaged coordinate is zero. -/
theorem mistPaperLeftBlockInfluence_permutedHeadAverage_active_zero
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (π : Equiv.Perm (Fin ((n + 1) + 1)))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (L : ℕ) (f : NonemptyTensorPowerType X (n + 1) → ℝ) :
    mistPaperLeftBlockInfluence PXY EX (n + 1) L
        (tensorPrefixPermutedHeadAverage π
          (paperLeftMarginalSeq
            (tensorPrefixPermuteProb (X := X × Y) π PXY) 0) f)
        (π.symm 0)
      = 0 := by
  let PXYπ : ℕ → FiniteProbabilityMass (X × Y) :=
    tensorPrefixPermuteProb (X := X × Y) π PXY
  simpa [mistPaperLeftBlockInfluence, pairLeftSourceModel, PXYπ] using
    lowDegreeInfluence_permutedHeadAverage_active_zero
      (Pperm := paperLeftMarginalSeq PXYπ)
      (Porig := paperLeftMarginalSeq PXY)
      (Eperm := mistPaperLeftPermutedCompleteEnsemble π PXY EX)
      (Eorig := EX)
      π
      (mistPaperLeftPermutedCompleteEnsemble_basis_fin π PXY EX)
      f L

/-- Right low-degree influence at the averaged coordinate is zero. -/
theorem mistPaperRightBlockInfluence_permutedHeadAverage_active_zero
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (π : Equiv.Perm (Fin ((n + 1) + 1)))
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    (L : ℕ) (g : NonemptyTensorPowerType Y (n + 1) → ℝ) :
    mistPaperRightBlockInfluence PXY EY (n + 1) L
        (tensorPrefixPermutedHeadAverage π
          (paperRightMarginalSeq
            (tensorPrefixPermuteProb (X := X × Y) π PXY) 0) g)
        (π.symm 0)
      = 0 := by
  let PXYπ : ℕ → FiniteProbabilityMass (X × Y) :=
    tensorPrefixPermuteProb (X := X × Y) π PXY
  simpa [mistPaperRightBlockInfluence, pairRightSourceModel, PXYπ] using
    lowDegreeInfluence_permutedHeadAverage_active_zero
      (Pperm := paperRightMarginalSeq PXYπ)
      (Porig := paperRightMarginalSeq PXY)
      (Eperm := mistPaperRightPermutedCompleteEnsemble π PXY EY)
      (Eorig := EY)
      π
      (mistPaperRightPermutedCompleteEnsemble_basis_fin π PXY EY)
      g L

/-- Left low-degree influences cannot increase under a canonical coordinate average. -/
theorem mistPaperLeftBlockInfluence_permutedHeadAverage_le
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (π : Equiv.Perm (Fin ((n + 1) + 1)))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (L : ℕ) (f : NonemptyTensorPowerType X (n + 1) → ℝ)
    (j : Fin ((n + 1) + 1)) :
    mistPaperLeftBlockInfluence PXY EX (n + 1) L
        (tensorPrefixPermutedHeadAverage π
          (paperLeftMarginalSeq
            (tensorPrefixPermuteProb (X := X × Y) π PXY) 0) f)
        j
      ≤
    mistPaperLeftBlockInfluence PXY EX (n + 1) L f j := by
  let PXYπ : ℕ → FiniteProbabilityMass (X × Y) :=
    tensorPrefixPermuteProb (X := X × Y) π PXY
  simpa [mistPaperLeftBlockInfluence, pairLeftSourceModel, PXYπ] using
    lowDegreeInfluence_permutedHeadAverage_le
      (Pperm := paperLeftMarginalSeq PXYπ)
      (Porig := paperLeftMarginalSeq PXY)
      (Eperm := mistPaperLeftPermutedCompleteEnsemble π PXY EX)
      (Eorig := EX)
      π
      (mistPaperLeftPermutedCompleteEnsemble_basis_fin π PXY EX)
      f L j

/-- Right low-degree influences cannot increase under a canonical coordinate average. -/
theorem mistPaperRightBlockInfluence_permutedHeadAverage_le
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (π : Equiv.Perm (Fin ((n + 1) + 1)))
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    (L : ℕ) (g : NonemptyTensorPowerType Y (n + 1) → ℝ)
    (j : Fin ((n + 1) + 1)) :
    mistPaperRightBlockInfluence PXY EY (n + 1) L
        (tensorPrefixPermutedHeadAverage π
          (paperRightMarginalSeq
            (tensorPrefixPermuteProb (X := X × Y) π PXY) 0) g)
        j
      ≤
    mistPaperRightBlockInfluence PXY EY (n + 1) L g j := by
  let PXYπ : ℕ → FiniteProbabilityMass (X × Y) :=
    tensorPrefixPermuteProb (X := X × Y) π PXY
  simpa [mistPaperRightBlockInfluence, pairRightSourceModel, PXYπ] using
    lowDegreeInfluence_permutedHeadAverage_le
      (Pperm := paperRightMarginalSeq PXYπ)
      (Porig := paperRightMarginalSeq PXY)
      (Eperm := mistPaperRightPermutedCompleteEnsemble π PXY EY)
      (Eorig := EY)
      π
      (mistPaperRightPermutedCompleteEnsemble_basis_fin π PXY EY)
      g L j

/-- Left ordinary influence at the averaged coordinate is zero. -/
theorem pairLeftSourceModel_permutedHeadAverage_influence_active_zero
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (π : Equiv.Perm (Fin ((n + 1) + 1)))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (f : NonemptyTensorPowerType X (n + 1) → ℝ) :
    (pairLeftSourceModel EX (n + 1)
        (tensorPrefixPermutedHeadAverage π
          (paperLeftMarginalSeq
            (tensorPrefixPermuteProb (X := X × Y) π PXY) 0) f)).influence
        (π.symm 0)
      = 0 := by
  let PXYπ : ℕ → FiniteProbabilityMass (X × Y) :=
    tensorPrefixPermuteProb (X := X × Y) π PXY
  simpa [pairLeftSourceModel, PXYπ] using
    influence_permutedHeadAverage_active_zero
      (Pperm := paperLeftMarginalSeq PXYπ)
      (Porig := paperLeftMarginalSeq PXY)
      (Eperm := mistPaperLeftPermutedCompleteEnsemble π PXY EX)
      (Eorig := EX)
      π
      (mistPaperLeftPermutedCompleteEnsemble_basis_fin π PXY EX)
      f

/-- Right ordinary influence at the averaged coordinate is zero. -/
theorem pairRightSourceModel_permutedHeadAverage_influence_active_zero
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (π : Equiv.Perm (Fin ((n + 1) + 1)))
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    (g : NonemptyTensorPowerType Y (n + 1) → ℝ) :
    (pairRightSourceModel EY (n + 1)
        (tensorPrefixPermutedHeadAverage π
          (paperRightMarginalSeq
            (tensorPrefixPermuteProb (X := X × Y) π PXY) 0) g)).influence
        (π.symm 0)
      = 0 := by
  let PXYπ : ℕ → FiniteProbabilityMass (X × Y) :=
    tensorPrefixPermuteProb (X := X × Y) π PXY
  simpa [pairRightSourceModel, PXYπ] using
    influence_permutedHeadAverage_active_zero
      (Pperm := paperRightMarginalSeq PXYπ)
      (Porig := paperRightMarginalSeq PXY)
      (Eperm := mistPaperRightPermutedCompleteEnsemble π PXY EY)
      (Eorig := EY)
      π
      (mistPaperRightPermutedCompleteEnsemble_basis_fin π PXY EY)
      g

/-- Left ordinary influences cannot increase under canonical coordinate averaging. -/
theorem pairLeftSourceModel_permutedHeadAverage_influence_le
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (π : Equiv.Perm (Fin ((n + 1) + 1)))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq PXY i) m)
    (f : NonemptyTensorPowerType X (n + 1) → ℝ)
    (j : Fin ((n + 1) + 1)) :
    (pairLeftSourceModel EX (n + 1)
        (tensorPrefixPermutedHeadAverage π
          (paperLeftMarginalSeq
            (tensorPrefixPermuteProb (X := X × Y) π PXY) 0) f)).influence j
      ≤
    (pairLeftSourceModel EX (n + 1) f).influence j := by
  let PXYπ : ℕ → FiniteProbabilityMass (X × Y) :=
    tensorPrefixPermuteProb (X := X × Y) π PXY
  simpa [pairLeftSourceModel, PXYπ] using
    influence_permutedHeadAverage_le
      (Pperm := paperLeftMarginalSeq PXYπ)
      (Porig := paperLeftMarginalSeq PXY)
      (Eperm := mistPaperLeftPermutedCompleteEnsemble π PXY EX)
      (Eorig := EX)
      π
      (mistPaperLeftPermutedCompleteEnsemble_basis_fin π PXY EX)
      f j

/-- Right ordinary influences cannot increase under canonical coordinate averaging. -/
theorem pairRightSourceModel_permutedHeadAverage_influence_le
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (π : Equiv.Perm (Fin ((n + 1) + 1)))
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq PXY i) m)
    (g : NonemptyTensorPowerType Y (n + 1) → ℝ)
    (j : Fin ((n + 1) + 1)) :
    (pairRightSourceModel EY (n + 1)
        (tensorPrefixPermutedHeadAverage π
          (paperRightMarginalSeq
            (tensorPrefixPermuteProb (X := X × Y) π PXY) 0) g)).influence j
      ≤
    (pairRightSourceModel EY (n + 1) g).influence j := by
  let PXYπ : ℕ → FiniteProbabilityMass (X × Y) :=
    tensorPrefixPermuteProb (X := X × Y) π PXY
  simpa [pairRightSourceModel, PXYπ] using
    influence_permutedHeadAverage_le
      (Pperm := paperRightMarginalSeq PXYπ)
      (Porig := paperRightMarginalSeq PXY)
      (Eperm := mistPaperRightPermutedCompleteEnsemble π PXY EY)
      (Eorig := EY)
      π
      (mistPaperRightPermutedCompleteEnsemble_basis_fin π PXY EY)
      g j

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
