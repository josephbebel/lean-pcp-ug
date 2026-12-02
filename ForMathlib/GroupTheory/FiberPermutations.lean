import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Subgroup.Defs

/-!
# Permutations preserving the fibers of a function

The subgroup of permutations preserving a function is the product of the
symmetric groups of its fibers. The equivalence is restriction to each fiber.
-/

namespace Equiv.Perm

variable {α β : Type*}

/-- Permutations of the domain that preserve the value of `f` at each point. -/
def fiberPreservingSubgroup (f : α → β) : Subgroup (Perm α) where
  carrier := {g | ∀ x, f (g x) = f x}
  one_mem' := fun _ => rfl
  mul_mem' hg hh x := (hg _).trans (hh x)
  inv_mem' {g} hg x := by simpa using (hg (g⁻¹ x)).symm

@[simp]
theorem mem_fiberPreservingSubgroup (f : α → β) (g : Perm α) :
    g ∈ fiberPreservingSubgroup f ↔ ∀ x, f (g x) = f x :=
  Iff.rfl

/-- Restriction identifies permutations preserving `f` with an independent
choice of a permutation on each fiber of `f`. -/
def fiberPreservingMulEquiv (f : α → β) :
    fiberPreservingSubgroup f ≃* (∀ b, Perm {x // f x = b}) where
  toFun g b := g.1.subtypePerm fun x => by
    rw [g.2 x]
  invFun p :=
    ⟨(sigmaFiberEquiv f).permCongr (sigmaCongrRight p), fun _ => by
      simp only [permCongr_apply]
      exact ((p _) ⟨_, rfl⟩).property⟩
  left_inv g := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    rfl
  right_inv p := by
    funext b
    apply Equiv.ext
    intro x
    rcases x with ⟨x, rfl⟩
    rfl
  map_mul' g h := by
    funext b
    apply Equiv.ext
    intro x
    rfl

@[simp]
theorem fiberPreservingMulEquiv_apply (f : α → β) (g : fiberPreservingSubgroup f)
    (b : β) (x : {x // f x = b}) :
    (fiberPreservingMulEquiv f g b x).1 = g.1 x :=
  rfl

end Equiv.Perm
