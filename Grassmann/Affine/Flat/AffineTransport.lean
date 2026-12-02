import Grassmann.Affine.Flat.Semilinear
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Semilinear transport of affine flats

The map on linear directions and the induced map on their quotients give a
bijection of affine flats, preserving the incidence relation with points.
-/

namespace Grassmann.Affine.CarrierAffFlat

variable {K L V W : Type*} [Field K] [Field L]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W]

variable (σ : K ≃+* L)
local instance : RingHomInvPair σ.toRingHom σ.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv σ
local instance : RingHomInvPair σ.symm.toRingHom σ.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm σ

/-- A semilinear equivalence acts on directions and their quotient spaces. -/
def semilinearEquiv (e : V ≃ₛₗ[σ.toRingHom] W) (k : ℕ) :
    CarrierAffFlat K V k ≃ CarrierAffFlat L W k :=
  Equiv.sigmaCongr (LinFlat.semilinearEquiv σ e k) fun P =>
    (Submodule.Quotient.equiv P.carrier _ e rfl).toEquiv

/-- Incidence of an affine flat and a point is preserved in both directions. -/
@[simp]
theorem mem_carrier_semilinearEquiv_iff (e : V ≃ₛₗ[σ.toRingHom] W)
    {k : ℕ} (F : CarrierAffFlat K V k) (x : V) :
    e x ∈ (semilinearEquiv σ e k F).carrier ↔ x ∈ F.carrier := by
  let Q := Submodule.Quotient.equiv F.dir.carrier
    (LinFlat.semilinearEquiv σ e k F.dir).carrier e rfl
  change Q (Submodule.Quotient.mk x) = Q F.coset ↔ Submodule.Quotient.mk x = F.coset
  exact Q.injective.eq_iff

/-- The point set of the transported flat is the image of the original point set. -/
theorem carrier_semilinearEquiv (e : V ≃ₛₗ[σ.toRingHom] W)
    {k : ℕ} (F : CarrierAffFlat K V k) :
    (semilinearEquiv σ e k F).carrier = e '' F.carrier := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [mem_carrier_semilinearEquiv_iff]
  constructor
  · exact fun hx => ⟨x, hx, rfl⟩
  · rintro ⟨z, hz, hzx⟩
    exact e.injective hzx ▸ hz

/-- The incident points on either side correspond by the same semilinear map. -/
def pointSetSemilinearEquiv (e : V ≃ₛₗ[σ.toRingHom] W)
    {k : ℕ} (F : CarrierAffFlat K V k) :
    F.PointSet ≃ (semilinearEquiv σ e k F).PointSet :=
  e.toEquiv.subtypeEquiv (fun x => (mem_carrier_semilinearEquiv_iff σ e F x).symm)

end Grassmann.Affine.CarrierAffFlat
