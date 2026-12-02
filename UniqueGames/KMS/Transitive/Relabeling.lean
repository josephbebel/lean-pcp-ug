import UniqueGames.KMS.Transitive.Family
import Mathlib.Tactic

/-!
# Khot–Minzer–Safra (KMS): relabeling the colors of mixed constraints

The paper takes the color alphabet to be the set of eligible linear functionals. The executable
encoding of the reduction instead numbers those functionals by an ordered finite list, separately
at each endpoint. This file defines `relabelConstraint`, which transports a one-to-one or 2-to-2
constraint along permutations of the source, target and quotient coordinates, and proves that it
preserves acceptance (`accepts_relabelConstraint_iff`), the constraint kind and cloud
compatibility (`cloudCompatible_relabelConstraint_iff`). The raw conflict-word evaluator
(`UniqueGames.KMS.Raw.Conflict`) uses it.
-/

namespace UniqueGames.KMS
namespace TransitiveGame

open TransitiveColoring

/-! ## Constraint transport -/

/-- Relabel the source and target color coordinates of a mixed constraint. -/
def relabelConstraint {n t : ℕ}
    (source target : Equiv.Perm (Fin n)) (quotient : Equiv.Perm (Fin t)) :
    Constraint n t → Constraint n t
  | .oneToOne σ =>
      .oneToOne ((source.symm.trans σ).trans target)
  | .twoToTwo π₁ π₂ =>
      .twoToTwo (quotient ∘ π₁ ∘ source.symm) (quotient ∘ π₂ ∘ target.symm)

@[simp] theorem relabelConstraint_oneToOne_id {n t : ℕ}
    (label : Equiv.Perm (Fin n)) (quotient : Equiv.Perm (Fin t)) :
    relabelConstraint label label quotient
        (.oneToOne (n := n) (t := t) (1 : Equiv.Perm (Fin n))) =
      .oneToOne (n := n) (t := t) (1 : Equiv.Perm (Fin n)) := by
  apply congrArg Constraint.oneToOne
  ext i
  simp

theorem accepts_relabelConstraint_iff {n t : ℕ}
    (source target : Equiv.Perm (Fin n)) (quotient : Equiv.Perm (Fin t))
    (c : Constraint n t)
    (a b : Fin n) :
    accepts (relabelConstraint source target quotient c) a b ↔
      accepts c (source.symm a) (target.symm b) := by
  cases c with
  | oneToOne σ =>
      change target (σ (source.symm a)) = b ↔
        σ (source.symm a) = target.symm b
      constructor
      · intro h
        simpa using congrArg target.symm h
      · intro h
        simpa using congrArg target h
  | twoToTwo π₁ π₂ =>
      change quotient (π₁ (source.symm a)) = quotient (π₂ (target.symm b)) ↔
        π₁ (source.symm a) = π₂ (target.symm b)
      exact Equiv.apply_eq_iff_eq quotient

theorem sameKind_relabelConstraint {n t : ℕ}
    (source target : Equiv.Perm (Fin n)) (quotient : Equiv.Perm (Fin t))
    (c c' : Constraint n t) :
    sameKind c c' ↔
      sameKind (relabelConstraint source target quotient c)
        (relabelConstraint source target quotient c') := by
  cases c <;> cases c' <;> simp [sameKind, relabelConstraint]

end TransitiveGame

namespace TransitiveFamily

open TransitiveColoring
open TransitiveGame

/-- Relabeling a constraint and permuting both cubes by the matching coordinates preserves cloud
compatibility. -/
theorem cloudCompatible_relabelConstraint_iff {n t : ℕ}
    (source target : Equiv.Perm (Fin n)) (quotient : Equiv.Perm (Fin t))
    (c : Constraint n t)
    (A B : Boolean.BooleanCube n) :
    cloudCompatible (relabelConstraint source target quotient c)
        (permuteCube source A) (permuteCube target B) ↔
      cloudCompatible c A B := by
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    refine ⟨source.symm a, ?_, target.symm b, ?_, ?_⟩
    · simpa [permuteCube] using ha
    · simpa [permuteCube] using hb
    · exact (accepts_relabelConstraint_iff source target quotient c a b).1 hab
  · rintro ⟨a, ha, b, hb, hab⟩
    refine ⟨source a, ?_, target b, ?_, ?_⟩
    · simpa [permuteCube] using ha
    · simpa [permuteCube] using hb
    · apply (accepts_relabelConstraint_iff source target quotient c
        (source a) (target b)).2
      simpa using hab

end TransitiveFamily
end UniqueGames.KMS
