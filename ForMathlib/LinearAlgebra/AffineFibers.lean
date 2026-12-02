import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.Module.Submodule.Map

/-!
# Affine preimages of submodules

Translating by a point of a nonempty affine preimage identifies it with the
comap submodule. This gives a cardinality formula and a bound for injective
linear maps.
-/

namespace ForMathlib

variable {K U V : Type*} [DivisionRing K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

/-- Translate an affine preimage by one of its points. -/
def affinePreimageEquivComap (W : Submodule K V) (L : U →ₗ[K] V) (a : V)
    (z₀ : U) (hz₀ : a + L z₀ ∈ W) : {z : U // a + L z ∈ W} ≃ W.comap L where
  toFun z := ⟨z.val - z₀, by
    change L (z.val - z₀) ∈ W
    rw [map_sub]
    have hz := W.sub_mem z.property hz₀
    rwa [add_sub_add_left_eq_sub] at hz⟩
  invFun v := ⟨z₀ + v.val, by
    rw [map_add, ← add_assoc]
    exact W.add_mem hz₀ v.property⟩
  left_inv z := by
    apply Subtype.ext
    change z₀ + (z.val - z₀) = z.val
    rw [add_comm, sub_add_cancel]
  right_inv v := Subtype.ext (add_sub_cancel_left z₀ v.val)

/-- A nonempty affine preimage has the cardinality of the corresponding
linear submodule. -/
theorem natCard_affinePreimage_eq [Module.Finite K U]
    (W : Submodule K V) (L : U →ₗ[K] V) (a : V) (z₀ : U) (hz₀ : a + L z₀ ∈ W) :
    Nat.card {z : U // a + L z ∈ W} = Nat.card K ^ Module.finrank K (W.comap L) := by
  rw [Nat.card_congr (affinePreimageEquivComap W L a z₀ hz₀)]
  exact Module.natCard_eq_pow_finrank (K := K)

/-- With an injective direction map the affine preimage contains at most
as many points as the target submodule. -/
theorem natCard_affinePreimage_le [Finite V] (W : Submodule K V) (L : U →ₗ[K] V)
    (a : V) (hL : Function.Injective L) :
    Nat.card {z : U // a + L z ∈ W} ≤ Nat.card W :=
  Nat.card_le_card_of_injective (fun z => ⟨a + L z.val, z.property⟩) fun _ _ h =>
    Subtype.ext (hL (add_left_cancel (congrArg Subtype.val h)))

end ForMathlib
