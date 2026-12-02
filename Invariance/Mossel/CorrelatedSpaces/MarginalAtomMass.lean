import Invariance.Mossel.CorrelatedSpaces.Basic
import Invariance.MOO.Wolff

/-!
# Atom lower bounds for marginals of correlated coordinates

The hypotheses of Theorem 6.3 of Mossel, "Gaussian bounds for noise correlation of functions",
bound the atoms of each correlated coordinate pair, while the finite formalization also needs
bounds on the one-coordinate marginals. This file shows that a lower bound on the nonzero atoms
of a joint law gives the same lower bound on the nonzero atoms of each marginal.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- A nonzero left marginal atom contains a nonzero joint atom in its fiber. -/
theorem exists_joint_atom_ne_zero_of_marginalLeft_ne_zero
    (P : FiniteProbabilityMass (X × Y)) {x : X}
    (hx : (marginalLeft P).weight x ≠ 0) :
    ∃ y : Y, P.weight (x, y) ≠ 0 := by
  classical
  by_contra hnone
  have hzero : (∑ y : Y, P.weight (x, y)) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro y _hy
    exact not_not.mp ((not_exists.mp hnone) y)
  exact hx (by simpa [marginalLeft] using hzero)

/-- A nonzero right marginal atom contains a nonzero joint atom in its fiber. -/
theorem exists_joint_atom_ne_zero_of_marginalRight_ne_zero
    (P : FiniteProbabilityMass (X × Y)) {y : Y}
    (hy : (marginalRight P).weight y ≠ 0) :
    ∃ x : X, P.weight (x, y) ≠ 0 := by
  classical
  by_contra hnone
  have hzero : (∑ x : X, P.weight (x, y)) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro x _hx
    exact not_not.mp ((not_exists.mp hnone) x)
  exact hy (by simpa [marginalRight] using hzero)

/-- Each joint atom is bounded by its left marginal fiber mass. -/
theorem joint_atom_le_marginalLeft
    (P : FiniteProbabilityMass (X × Y)) (x : X) (y : Y) :
    P.weight (x, y) ≤ (marginalLeft P).weight x := by
  have hsingle :
      P.weight (x, y) ≤ ∑ y' : Y, P.weight (x, y') :=
    Finset.single_le_sum
      (fun y' _hy' => P.nonneg (x, y'))
      (Finset.mem_univ y)
  simpa [marginalLeft] using hsingle

/-- Each joint atom is bounded by its right marginal fiber mass. -/
theorem joint_atom_le_marginalRight
    (P : FiniteProbabilityMass (X × Y)) (x : X) (y : Y) :
    P.weight (x, y) ≤ (marginalRight P).weight y := by
  have hsingle :
      P.weight (x, y) ≤ ∑ x' : X, P.weight (x', y) :=
    Finset.single_le_sum
      (fun x' _hx' => P.nonneg (x', y))
      (Finset.mem_univ x)
  simpa [marginalRight] using hsingle

/-- Joint nonzero atom lower bounds descend to the left marginal. -/
theorem marginalLeft_nonzeroAtomMassAtLeast
    (P : FiniteProbabilityMass (X × Y)) {α : ℝ}
    (hatom : nonzeroAtomMassAtLeast P α) :
    nonzeroAtomMassAtLeast (marginalLeft P) α := by
  intro x hx
  rcases exists_joint_atom_ne_zero_of_marginalLeft_ne_zero P hx with ⟨y, hy⟩
  exact (hatom (x, y) hy).trans (joint_atom_le_marginalLeft P x y)

/-- Joint nonzero atom lower bounds descend to the right marginal. -/
theorem marginalRight_nonzeroAtomMassAtLeast
    (P : FiniteProbabilityMass (X × Y)) {α : ℝ}
    (hatom : nonzeroAtomMassAtLeast P α) :
    nonzeroAtomMassAtLeast (marginalRight P) α := by
  intro y hy
  rcases exists_joint_atom_ne_zero_of_marginalRight_ne_zero P hy with ⟨x, hx⟩
  exact (hatom (x, y) hx).trans (joint_atom_le_marginalRight P x y)

/--
Joint nonzero atom lower bounds descend to the left marginal, stated with
`Invariance.MOO.nonzeroAtomMassAtLeast` as used by the finite-atom hypercontractivity results.
-/
theorem marginalLeft_hypercontractivity_nonzeroAtomMassAtLeast
    (P : FiniteProbabilityMass (X × Y)) {α : ℝ}
    (hatom : Invariance.MOO.nonzeroAtomMassAtLeast P α) :
    Invariance.MOO.nonzeroAtomMassAtLeast (marginalLeft P) α := by
  intro x hx
  rcases exists_joint_atom_ne_zero_of_marginalLeft_ne_zero P hx with ⟨y, hy⟩
  exact (hatom (x, y) hy).trans (joint_atom_le_marginalLeft P x y)

/--
Joint nonzero atom lower bounds descend to the right marginal, stated with
`Invariance.MOO.nonzeroAtomMassAtLeast` as used by the finite-atom hypercontractivity results.
-/
theorem marginalRight_hypercontractivity_nonzeroAtomMassAtLeast
    (P : FiniteProbabilityMass (X × Y)) {α : ℝ}
    (hatom : Invariance.MOO.nonzeroAtomMassAtLeast P α) :
    Invariance.MOO.nonzeroAtomMassAtLeast (marginalRight P) α := by
  intro y hy
  rcases exists_joint_atom_ne_zero_of_marginalRight_ne_zero P hy with ⟨x, hx⟩
  exact (hatom (x, y) hx).trans (joint_atom_le_marginalRight P x y)

end FiniteProbabilityMass

end

end Invariance.Mossel
