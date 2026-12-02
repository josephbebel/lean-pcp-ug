import Invariance.Mossel.CorrelatedSpaces.Cheeger

/-!
# Full support gives maximal correlation below one

For a finite correlated pair `(X, Y)` in which every joint atom `(x, y)` has mass at least
`α > 0`, the bipartite support graph is connected, and the Cheeger-type bound of Mossel,
*Gaussian bounds for noise correlation of functions* (Lemma 2.9), gives maximal correlation at
most `1 - α² / 2 < 1`. For example, the long-code projection block law has a positive lower
bound on every atom when `0 ≤ ρ < 1`, which gives `projectionBlockJointMass_maxCorrelationAtMost`.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- If every joint atom has positive mass, every left marginal atom has positive mass. -/
theorem marginalLeft_weight_pos_of_joint_atom_pos [Nonempty Y]
    (P : FiniteProbabilityMass (X × Y))
    (hpos : ∀ x : X, ∀ y : Y, 0 < P.weight (x, y)) (x : X) :
    0 < (marginalLeft P).weight x := by
  classical
  rcases (inferInstance : Nonempty Y) with ⟨y0⟩
  have hsingle :
      P.weight (x, y0) ≤ ∑ y : Y, P.weight (x, y) :=
    Finset.single_le_sum
      (fun y _hy => (hpos x y).le)
      (Finset.mem_univ y0)
  simpa [marginalLeft] using lt_of_lt_of_le (hpos x y0) hsingle

/-- If every joint atom has positive mass, every right marginal atom has positive mass. -/
theorem marginalRight_weight_pos_of_joint_atom_pos [Nonempty X]
    (P : FiniteProbabilityMass (X × Y))
    (hpos : ∀ x : X, ∀ y : Y, 0 < P.weight (x, y)) (y : Y) :
    0 < (marginalRight P).weight y := by
  classical
  rcases (inferInstance : Nonempty X) with ⟨x0⟩
  have hsingle :
      P.weight (x0, y) ≤ ∑ x : X, P.weight (x, y) :=
    Finset.single_le_sum
      (fun x _hx => (hpos x y).le)
      (Finset.mem_univ x0)
  simpa [marginalRight] using lt_of_lt_of_le (hpos x0 y) hsingle

/--
If every left-right atom has positive mass, the bipartite positive-support
graph is connected.
-/
theorem bipartiteSupportGraphConnected_of_joint_atom_pos
    [Nonempty X] [Nonempty Y]
    (P : FiniteProbabilityMass (X × Y))
    (hpos : ∀ x : X, ∀ y : Y, 0 < P.weight (x, y)) :
    bipartiteSupportGraphConnected P := by
  intro u v
  cases u with
  | inl x =>
      cases v with
      | inl x' =>
          rcases (inferInstance : Nonempty Y) with ⟨y0⟩
          exact
            (Relation.ReflTransGen.single
              (show bipartiteSupportEdge P (Sum.inl x) (Sum.inr y0) from
                hpos x y0)).tail
              (show bipartiteSupportEdge P (Sum.inr y0) (Sum.inl x') from
                hpos x' y0)
      | inr y =>
          exact
            Relation.ReflTransGen.single
              (show bipartiteSupportEdge P (Sum.inl x) (Sum.inr y) from
                hpos x y)
  | inr y =>
      cases v with
      | inl x =>
          exact
            Relation.ReflTransGen.single
              (show bipartiteSupportEdge P (Sum.inr y) (Sum.inl x) from
                hpos x y)
      | inr y' =>
          rcases (inferInstance : Nonempty X) with ⟨x0⟩
          exact
            (Relation.ReflTransGen.single
              (show bipartiteSupportEdge P (Sum.inr y) (Sum.inl x0) from
                hpos x0 y)).tail
              (show bipartiteSupportEdge P (Sum.inl x0) (Sum.inr y') from
                hpos x0 y')

/-- If every joint atom has mass at least `α > 0`, the bipartite support graph is connected. -/
theorem bipartiteSupportGraphConnected_of_atomMassAtLeast_pos
    [Nonempty X] [Nonempty Y]
    (P : FiniteProbabilityMass (X × Y)) {α : ℝ}
    (hα0 : 0 < α) (hα : atomMassAtLeast P α) :
    bipartiteSupportGraphConnected P := by
  exact bipartiteSupportGraphConnected_of_joint_atom_pos P
    (fun x y => lt_of_lt_of_le hα0 (hα (x, y)))

/--
If every joint atom of `P` has mass at least `α > 0`, then `P` has maximal correlation at most
`1 - α² / 2` (Cheeger's bound applied to the connected support graph).
-/
theorem maxCorrelationAtMost_of_atomMassAtLeast_pos
    [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    (P : FiniteProbabilityMass (X × Y)) {α : ℝ}
    (hα0 : 0 < α) (hα : atomMassAtLeast P α) :
    maxCorrelationAtMost P (1 - α ^ (2 : ℕ) / 2) := by
  let hpos : ∀ x : X, ∀ y : Y, 0 < P.weight (x, y) :=
    fun x y => lt_of_lt_of_le hα0 (hα (x, y))
  have hleft : ∀ x : X, (marginalLeft P).weight x ≠ 0 := by
    intro x
    exact ne_of_gt (marginalLeft_weight_pos_of_joint_atom_pos P hpos x)
  have hright : ∀ y : Y, (marginalRight P).weight y ≠ 0 := by
    intro y
    exact ne_of_gt (marginalRight_weight_pos_of_joint_atom_pos P hpos y)
  exact maxCorrelationAtMost_of_atomBound_graphConnected
    P hleft hright (le_of_lt hα0) hα.nonzero
    (bipartiteSupportGraphConnected_of_atomMassAtLeast_pos P hα0 hα)

/-- For `α > 0`, the correlation bound `1 - α² / 2` is strictly below one. -/
theorem one_sub_atom_sq_div_two_lt_one {α : ℝ} (hα0 : 0 < α) :
    1 - α ^ (2 : ℕ) / 2 < 1 := by
  have hsquare_pos : 0 < α ^ (2 : ℕ) := by
    positivity
  nlinarith

end FiniteProbabilityMass

end

end Invariance.Mossel
