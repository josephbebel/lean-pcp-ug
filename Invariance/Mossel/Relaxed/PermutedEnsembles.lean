import Invariance.Mossel.TensorPrefix.CompletePermutation
import Invariance.Mossel.Relaxed.AverageInfluence

/-!
# Permuted complete ensembles for products of correlated spaces

Given complete orthonormal ensembles `EX`, `EY` for the left and right marginals of a sequence
of correlated spaces `PXY`, this file builds the complete ensembles for the coordinate-permuted
sequence `tensorPrefixPermuteProb π PXY`, and shows that at coordinate `i < N + 1` their bases
are those of `EX (π.symm i)` and `EY (π.symm i)`.
-/

namespace Invariance.Mossel


open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {m N : ℕ}

theorem paperLeftMarginalSeq_tensorPrefixPermuteProb
    (π : Equiv.Perm (Fin (N + 1)))
    (PXY : ℕ → FiniteProbabilityMass (X × Y)) (t : ℕ) :
    paperLeftMarginalSeq (tensorPrefixPermuteProb (X := X × Y) π PXY) t =
      tensorPrefixPermuteProb (X := X) π (paperLeftMarginalSeq PXY) t := by
  unfold paperLeftMarginalSeq tensorPrefixPermuteProb
  by_cases ht : t < N + 1
  · simp [ht]
  · simp [ht]

theorem paperRightMarginalSeq_tensorPrefixPermuteProb
    (π : Equiv.Perm (Fin (N + 1)))
    (PXY : ℕ → FiniteProbabilityMass (X × Y)) (t : ℕ) :
    paperRightMarginalSeq (tensorPrefixPermuteProb (X := X × Y) π PXY) t =
      tensorPrefixPermuteProb (X := Y) π (paperRightMarginalSeq PXY) t := by
  unfold paperRightMarginalSeq tensorPrefixPermuteProb
  by_cases ht : t < N + 1
  · simp [ht]
  · simp [ht]

/-- Complete orthonormal ensembles for the left marginals of the coordinate-permuted sequence
`tensorPrefixPermuteProb π PXY`, obtained by permuting `EX`. -/
def mistPaperLeftPermutedCompleteEnsemble
    (π : Equiv.Perm (Fin (N + 1)))
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (paperLeftMarginalSeq PXY i) m) :
    ∀ t : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperLeftMarginalSeq
          (tensorPrefixPermuteProb (X := X × Y) π PXY) t) m :=
  fun t =>
    cast
      ((paperLeftMarginalSeq_tensorPrefixPermuteProb π PXY t).symm)
      (tensorPrefixPermuteCompleteEnsemble π (paperLeftMarginalSeq PXY) EX t)

/-- Complete orthonormal ensembles for the right marginals of the coordinate-permuted sequence
`tensorPrefixPermuteProb π PXY`, obtained by permuting `EY`. -/
def mistPaperRightPermutedCompleteEnsemble
    (π : Equiv.Perm (Fin (N + 1)))
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (paperRightMarginalSeq PXY i) m) :
    ∀ t : ℕ,
      CompleteFiniteOrthonormalEnsemble
        (paperRightMarginalSeq
          (tensorPrefixPermuteProb (X := X × Y) π PXY) t) m :=
  fun t =>
    cast
      ((paperRightMarginalSeq_tensorPrefixPermuteProb π PXY t).symm)
      (tensorPrefixPermuteCompleteEnsemble π (paperRightMarginalSeq PXY) EY t)

theorem mistPaperLeftPermutedCompleteEnsemble_basis_fin
    (π : Equiv.Perm (Fin (N + 1)))
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (paperLeftMarginalSeq PXY i) m)
    (i : Fin (N + 1)) (a : Fin (m + 1)) (x : X) :
    (mistPaperLeftPermutedCompleteEnsemble π PXY EX i).ensemble.basis a x =
      (EX (π.symm i)).ensemble.basis a x := by
  unfold mistPaperLeftPermutedCompleteEnsemble
  simp [tensorPrefixPermuteCompleteEnsemble_basis_fin]

theorem mistPaperRightPermutedCompleteEnsemble_basis_fin
    (π : Equiv.Perm (Fin (N + 1)))
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EY : ∀ i : ℕ,
      CompleteFiniteOrthonormalEnsemble (paperRightMarginalSeq PXY i) m)
    (i : Fin (N + 1)) (a : Fin (m + 1)) (y : Y) :
    (mistPaperRightPermutedCompleteEnsemble π PXY EY i).ensemble.basis a y =
      (EY (π.symm i)).ensemble.basis a y := by
  unfold mistPaperRightPermutedCompleteEnsemble
  simp [tensorPrefixPermuteCompleteEnsemble_basis_fin]

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
