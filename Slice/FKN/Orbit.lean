import ForMathlib.GroupTheory.FiberPermutations
import Slice.FKN.TranspositionAction
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.RepresentationTheory.Basic

/-!
# The multislice as a coset space

The coordinate-permutation action is transitive. The stabilizer of a word is
the product of the permutation groups of its color classes, and functions
on the multislice form the associated coset representation.
-/

namespace Slice.FKN

open scoped BigOperators

noncomputable section

attribute [local instance] multisliceMulAction

variable {n c : ℕ} {κ : Fin c → ℕ}

theorem multislice_stabilizer_eq_fiberPreservingSubgroup (u : Multislice n c κ) :
    MulAction.stabilizer (Equiv.Perm (Fin n)) u = Equiv.Perm.fiberPreservingSubgroup u.val := by
  ext g
  change permAction g⁻¹ u = u ↔ g ∈ Equiv.Perm.fiberPreservingSubgroup u.val
  rw [← Subgroup.inv_mem_iff (H := Equiv.Perm.fiberPreservingSubgroup u.val)]
  exact ⟨fun h x => congrFun (congrArg Subtype.val h) x, fun h => Subtype.ext (funext h)⟩

/-- The stabilizer of a multislice word acts by an independent permutation of
each of its color classes. -/
def multisliceStabilizerMulEquiv (u : Multislice n c κ) :
    MulAction.stabilizer (Equiv.Perm (Fin n)) u ≃* (∀ i, Equiv.Perm (Fin (κ i))) := by
  rw [multislice_stabilizer_eq_fiberPreservingSubgroup]
  exact (Equiv.Perm.fiberPreservingMulEquiv u.val).trans
    (MulEquiv.piCongrRight fun i => Equiv.permCongrHom (Fintype.equivOfCardEq
      ((fiber_card u i).trans (Fintype.card_fin _).symm)))

/-- Sending the coset of a permutation to its action on `u` gives a bijection
from the cosets of the stabilizer to the multislice. -/
def quotientToMultislice (u : Multislice n c κ) :
    Equiv.Perm (Fin n) ⧸ MulAction.stabilizer (Equiv.Perm (Fin n)) u ≃ Multislice n c κ :=
  Equiv.ofBijective (MulAction.ofQuotientStabilizer (Equiv.Perm (Fin n)) u)
    ⟨MulAction.injective_ofQuotientStabilizer (Equiv.Perm (Fin n)) u, by
      intro v
      obtain ⟨g, hg⟩ := permAction_transitive u v
      refine ⟨QuotientGroup.mk g⁻¹, ?_⟩
      change permAction (g⁻¹)⁻¹ u = v
      simpa using hg⟩

@[simp]
theorem quotientToMultislice_mk (u : Multislice n c κ) (g : Equiv.Perm (Fin n)) :
    quotientToMultislice u (QuotientGroup.mk g) = permAction g⁻¹ u :=
  rfl

theorem quotientToMultislice_smul (u : Multislice n c κ) (g : Equiv.Perm (Fin n))
    (q : Equiv.Perm (Fin n) ⧸ MulAction.stabilizer (Equiv.Perm (Fin n)) u) :
    quotientToMultislice u (g • q) = g • quotientToMultislice u q :=
  MulAction.ofQuotientStabilizer_smul (Equiv.Perm (Fin n)) u g q

/-- Coefficients on the stabilizer cosets are complex-valued functions on the
multislice, via the quotient equivalence. -/
def cosetModuleEquivFunctions (u : Multislice n c κ) :
    MonoidAlgebra ℂ (Equiv.Perm (Fin n) ⧸ MulAction.stabilizer (Equiv.Perm (Fin n)) u) ≃ₗ[ℂ]
      (Multislice n c κ → ℂ) := by
  classical
  let Q := Equiv.Perm (Fin n) ⧸ MulAction.stabilizer (Equiv.Perm (Fin n)) u
  letI : Fintype Q := Fintype.ofFinite Q
  exact (MonoidAlgebra.coeffLinearEquiv ℂ).trans
    ((Finsupp.linearEquivFunOnFinite ℂ ℂ Q).trans (funCongrLinearEquiv (quotientToMultislice u)))

theorem cosetModuleEquivFunctions_action (u : Multislice n c κ) (g : Equiv.Perm (Fin n))
    (x : MonoidAlgebra ℂ (Equiv.Perm (Fin n) ⧸ MulAction.stabilizer (Equiv.Perm (Fin n)) u)) :
    cosetModuleEquivFunctions u (Representation.ofMulAction ℂ (Equiv.Perm (Fin n)) _ g x) =
      functionAction κ g (cosetModuleEquivFunctions u x) := by
  funext v
  change (Representation.ofMulAction ℂ (Equiv.Perm (Fin n)) _ g x).coeff
      ((quotientToMultislice u).symm v) =
    x.coeff ((quotientToMultislice u).symm (g⁻¹ • v))
  rw [Representation.coeff_ofMulAction]
  congr 1
  apply (quotientToMultislice u).injective
  rw [quotientToMultislice_smul]
  simp

end

end Slice.FKN
