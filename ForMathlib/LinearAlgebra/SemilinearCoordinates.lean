import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Pi

/-!
# Semilinear coordinates and dimension

A family of semilinear equivalences with a common scalar map acts coordinatewise.
Over isomorphic fields, a semilinear equivalence preserves finite rank, including
the finite rank of every submodule under its image map.
-/

namespace LinearEquiv

section Pi

variable {R S : Type*} [Semiring R] [Semiring S]
variable {σ : R →+* S} {τ : S →+* R} [RingHomInvPair σ τ] [RingHomInvPair τ σ]
variable {ι : Type*} {M N : ι → Type*}
variable [∀ i, AddCommMonoid (M i)] [∀ i, AddCommMonoid (N i)]
variable [∀ i, Module R (M i)] [∀ i, Module S (N i)]

/-- A family of semilinear equivalences with a common scalar map acts coordinatewise. -/
def piCongrRightSemilinear (e : ∀ i, M i ≃ₛₗ[σ] N i) :
    ((i : ι) → M i) ≃ₛₗ[σ] ((i : ι) → N i) where
  __ := AddEquiv.piCongrRight (fun i => (e i).toAddEquiv)
  map_smul' r x := funext (fun i => (e i).map_smulₛₗ r (x i))

@[simp]
theorem piCongrRightSemilinear_apply (e : ∀ i, M i ≃ₛₗ[σ] N i) (x : ∀ i, M i) (i : ι) :
    piCongrRightSemilinear e x i = e i (x i) :=
  rfl

end Pi

section Field

variable {K L : Type*} [DivisionRing K] [DivisionRing L]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W]

variable (σ : K ≃+* L)
local instance : RingHomInvPair σ.toRingHom σ.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv σ
local instance : RingHomInvPair σ.symm.toRingHom σ.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm σ

/-- Semilinear equivalence over a scalar isomorphism preserves finite rank. -/
theorem finrank_eq_of_semilinear (e : V ≃ₛₗ[σ.toRingHom] W) :
    Module.finrank K V = Module.finrank L W := by
  have hr := lift_rank_eq_of_equiv_equiv σ.toRingHom e.toAddEquiv σ.bijective
    (fun c x => e.map_smulₛₗ c x)
  simpa [Module.finrank] using congrArg Cardinal.toNat hr

/-- The image of a submodule under a semilinear equivalence has the same finite rank. -/
theorem finrank_map_eq_of_semilinear (e : V ≃ₛₗ[σ.toRingHom] W)
    (P : Submodule K V) :
    Module.finrank L (P.map (e : V →ₛₗ[σ.toRingHom] W)) = Module.finrank K P :=
  (finrank_eq_of_semilinear σ (e.submoduleMap P)).symm

/-- A basis of a finite-dimensional space gives coordinates over any isomorphic field. -/
noncomputable def ofFinrankEqSemilinear [Module.Finite K V] {n : ℕ}
    (h : Module.finrank K V = n) : V ≃ₛₗ[σ.toRingHom] (Fin n → L) :=
  (LinearEquiv.ofFinrankEq V (Fin n → K) (by simpa using h)).trans
    (piCongrRightSemilinear (σ := σ.toRingHom) (τ := σ.symm.toRingHom)
      (fun _ : Fin n => σ.toSemilinearEquiv))

end Field

end LinearEquiv
