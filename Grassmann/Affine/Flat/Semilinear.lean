import ForMathlib.LinearAlgebra.SemilinearCoordinates
import Grassmann.Affine.Graph.Adjacency

/-!
# Semilinear transport of linear flats

Taking the image under a semilinear equivalence identifies the two Grassmannians.
It preserves containment and the dimensions of intersections.
-/

namespace Grassmann.Affine.LinFlat

variable {K L V W : Type*} [Field K] [Field L]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W]

variable (σ : K ≃+* L)
local instance : RingHomInvPair σ.toRingHom σ.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv σ
local instance : RingHomInvPair σ.symm.toRingHom σ.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm σ

/-- Taking images gives an equivalence of the spaces of linear flats. -/
def semilinearEquiv (e : V ≃ₛₗ[σ.toRingHom] W) (k : ℕ) :
    LinFlat K V k ≃ LinFlat L W k where
  toFun P :=
    ⟨P.carrier.map (e : V →ₛₗ[σ.toRingHom] W),
      (e.finrank_map_eq_of_semilinear σ P.carrier).trans P.finrank_eq⟩
  invFun Q :=
    ⟨Q.carrier.map (e.symm : W →ₛₗ[σ.symm.toRingHom] V),
      (e.symm.finrank_map_eq_of_semilinear σ.symm Q.carrier).trans Q.finrank_eq⟩
  left_inv P := by
    apply LinFlat.ext
    exact (Submodule.map_symm_eq_iff e).2 rfl
  right_inv Q := by
    apply LinFlat.ext
    exact (Submodule.map_symm_eq_iff e).1 rfl

@[simp]
theorem semilinearEquiv_carrier (e : V ≃ₛₗ[σ.toRingHom] W)
    {k : ℕ} (P : LinFlat K V k) :
    (semilinearEquiv σ e k P).carrier = P.carrier.map (e : V →ₛₗ[σ.toRingHom] W) :=
  rfl

@[simp]
theorem semilinearEquiv_symm (e : V ≃ₛₗ[σ.toRingHom] W) (k : ℕ) :
    (semilinearEquiv σ e k).symm = semilinearEquiv σ.symm e.symm k := by
  ext P
  rfl

/-- Containment of flats, including point-flat and flat-hyperplane incidence, is preserved. -/
@[simp]
theorem semilinearEquiv_le_iff (e : V ≃ₛₗ[σ.toRingHom] W)
    {k l : ℕ} (P : LinFlat K V k) (Q : LinFlat K V l) :
    (semilinearEquiv σ e k P).carrier ≤ (semilinearEquiv σ e l Q).carrier ↔
      P.carrier ≤ Q.carrier :=
  Submodule.map_le_map_iff_of_injective e.injective P.carrier Q.carrier

/-- Transport of the incident flats of a fixed dimension through a given flat. -/
def aboveSemilinearEquiv (e : V ≃ₛₗ[σ.toRingHom] W)
    {k : ℕ} (P : LinFlat K V k) (l : ℕ) :
    P.Above l ≃ (semilinearEquiv σ e k P).Above l :=
  (semilinearEquiv σ e l).subtypeEquiv (fun Q => (semilinearEquiv_le_iff σ e P Q).symm)

/-- Transport of the incident flats of a fixed dimension contained in a given flat. -/
def belowSemilinearEquiv (e : V ≃ₛₗ[σ.toRingHom] W)
    {k : ℕ} (P : LinFlat K V k) (l : ℕ) :
    P.Below l ≃ (semilinearEquiv σ e k P).Below l :=
  (semilinearEquiv σ e l).subtypeEquiv (fun Q => (semilinearEquiv_le_iff σ e Q P).symm)

/-- The dimension of an intersection is preserved. -/
theorem finrank_inf_semilinearEquiv (e : V ≃ₛₗ[σ.toRingHom] W)
    {k l : ℕ} (P : LinFlat K V k) (Q : LinFlat K V l) :
    Module.finrank L ((semilinearEquiv σ e k P).carrier ⊓ (semilinearEquiv σ e l Q).carrier :
      Submodule L W) = Module.finrank K (P.carrier ⊓ Q.carrier : Submodule K V) := by
  rw [semilinearEquiv_carrier, semilinearEquiv_carrier, ← Submodule.map_inf _ e.injective]
  exact e.finrank_map_eq_of_semilinear σ _

/-- Semilinear coordinate changes preserve Grassmann adjacency. -/
@[simp]
theorem adjacent_semilinearEquiv_iff (e : V ≃ₛₗ[σ.toRingHom] W)
    {k : ℕ} (P Q : LinFlat K V k) :
    (semilinearEquiv σ e k P).Adjacent (semilinearEquiv σ e k Q) ↔ P.Adjacent Q := by
  unfold Adjacent
  rw [finrank_inf_semilinearEquiv]

end Grassmann.Affine.LinFlat
