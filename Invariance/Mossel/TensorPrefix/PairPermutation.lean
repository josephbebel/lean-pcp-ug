import Invariance.Mossel.LongCode.PaddedProjection.ProductOverlap
import Invariance.Mossel.TensorPrefix.Permutation

/-!
# Coordinate permutations of correlated product spaces

This file shows how the product of correlated pairs `pairTensorPrefixMass PXY n` (coordinate `i`
of `(x, y)` drawn from `PXY i`) transforms under a permutation `π` of the coordinates. Permuting
the laws is the same as reindexing the product by `π` on both sides, and
`pairAvg_pairTensorPrefixMass_permute` gives the resulting identity for `E[f(x) g(y)]`. In the
proof of the relaxed Majority Is Stablest bound (Proposition 1.15 of Mossel, "Gaussian bounds for
noise correlation of functions", Section 6.4) this transfers an estimate proved at coordinate `0`
to any coordinate (`Invariance.Mossel.Relaxed.CoordinateAveraging`).
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

universe u v

variable {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]

/-- The permutation `π` of coordinates applied to both factors of `X^{n+1} × Y^{n+1}`. -/
def pairTensorPrefixPermEquiv {n : ℕ}
    (π : Equiv.Perm (Fin (n + 1))) :
    (NonemptyTensorPowerType X n × NonemptyTensorPowerType Y n) ≃
      (NonemptyTensorPowerType X n × NonemptyTensorPowerType Y n) :=
  (tensorPrefixPermEquiv (X := X) (n := n) π).prodCongr
    (tensorPrefixPermEquiv (X := Y) (n := n) π)

/--
Reindexing the product of correlated pairs `pairTensorPrefixMass PXY n` by `π` gives the product
of the permuted sequence of laws `tensorPrefixPermuteProb π PXY` (equality of weights).
-/
theorem reindex_pairTensorPrefixMass_perm_weight
    {n : ℕ} (π : Equiv.Perm (Fin (n + 1)))
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (z : NonemptyTensorPowerType X n × NonemptyTensorPowerType Y n) :
    (reindexEquiv (pairTensorPrefixPermEquiv (X := X) (Y := Y) π).symm
        (pairTensorPrefixMass PXY n)).weight z =
      (pairTensorPrefixMass
        (tensorPrefixPermuteProb (X := X × Y) π PXY) n).weight z := by
  unfold reindexEquiv
  change
    (pairTensorPrefixMass PXY n).weight
        (pairTensorPrefixPermEquiv (X := X) (Y := Y) π z)
      =
    (pairTensorPrefixMass
        (tensorPrefixPermuteProb (X := X × Y) π PXY) n).weight z
  rw [pairTensorPrefixMass_weight_eq_finprod PXY]
  rw [pairTensorPrefixMass_weight_eq_finprod
    (tensorPrefixPermuteProb (X := X × Y) π PXY)]
  calc
    (∏ i : Fin (n + 1),
        (PXY i).weight
          ((nonemptyTensorPowerFinEquiv X n
            (pairTensorPrefixPermEquiv (X := X) (Y := Y) π z).1 i),
            (nonemptyTensorPowerFinEquiv Y n
              (pairTensorPrefixPermEquiv (X := X) (Y := Y) π z).2 i)))
        =
      ∏ i : Fin (n + 1),
        (PXY i).weight
          ((nonemptyTensorPowerFinEquiv X n z.1 (π i)),
            (nonemptyTensorPowerFinEquiv Y n z.2 (π i))) := by
        refine Finset.prod_congr rfl ?_
        intro i _hi
        simp [pairTensorPrefixPermEquiv]
    _ =
      ∏ j : Fin (n + 1),
        (PXY (π.symm j)).weight
          ((nonemptyTensorPowerFinEquiv X n z.1 j),
            (nonemptyTensorPowerFinEquiv Y n z.2 j)) := by
        simpa using
          (Equiv.prod_comp π
            (fun j : Fin (n + 1) =>
              (PXY (π.symm j)).weight
                ((nonemptyTensorPowerFinEquiv X n z.1 j),
                  (nonemptyTensorPowerFinEquiv Y n z.2 j))))
    _ =
      ∏ j : Fin (n + 1),
        (tensorPrefixPermuteProb (X := X × Y) π PXY j).weight
          ((nonemptyTensorPowerFinEquiv X n z.1 j),
            (nonemptyTensorPowerFinEquiv Y n z.2 j)) := by
        refine Finset.prod_congr rfl ?_
        intro j _hj
        simp

/-- Average form of `reindex_pairTensorPrefixMass_perm_weight`. -/
theorem reindex_pairTensorPrefixMass_perm_avg
    {n : ℕ} (π : Equiv.Perm (Fin (n + 1)))
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (H : NonemptyTensorPowerType X n × NonemptyTensorPowerType Y n → ℝ) :
    (reindexEquiv (pairTensorPrefixPermEquiv (X := X) (Y := Y) π).symm
        (pairTensorPrefixMass PXY n)).avg H =
      (pairTensorPrefixMass
        (tensorPrefixPermuteProb (X := X × Y) π PXY) n).avg H := by
  unfold FiniteProbabilityMass.avg
  refine Finset.sum_congr rfl ?_
  intro z _hz
  rw [reindex_pairTensorPrefixMass_perm_weight π PXY z]

/--
Under the product of the permuted laws, `E[f(x) g(y)]` equals the same expectation under the
original product with `f` and `g` precomposed with the inverse coordinate permutation.
-/
theorem pairAvg_pairTensorPrefixMass_permute
    {n : ℕ} (π : Equiv.Perm (Fin (n + 1)))
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (f : NonemptyTensorPowerType X n → ℝ)
    (g : NonemptyTensorPowerType Y n → ℝ) :
    pairAvg
        (pairTensorPrefixMass
          (tensorPrefixPermuteProb (X := X × Y) π PXY) n) f g =
      pairAvg (pairTensorPrefixMass PXY n)
        (fun x => f ((tensorPrefixPermEquiv (X := X) (n := n) π).symm x))
        (fun y => g ((tensorPrefixPermEquiv (X := Y) (n := n) π).symm y)) := by
  change
    (pairTensorPrefixMass
        (tensorPrefixPermuteProb (X := X × Y) π PXY) n).avg
        (fun z => f z.1 * g z.2)
      =
    (pairTensorPrefixMass PXY n).avg
      (fun z =>
        f ((tensorPrefixPermEquiv (X := X) (n := n) π).symm z.1) *
          g ((tensorPrefixPermEquiv (X := Y) (n := n) π).symm z.2))
  rw [← reindex_pairTensorPrefixMass_perm_avg π PXY]
  rw [reindexEquiv_avg]
  rfl

end FiniteProbabilityMass

end

end Invariance.Mossel
