import Mathlib.Algebra.Algebra.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Binary linear retraction of a characteristic-two field

A field `F` of characteristic two is an `F₂ = ZMod 2`-vector space, and there is an `F₂`-linear
retraction `τ : F → F₂` with `τ(1) = 1` (`exists_binary_retraction`). Applying `τ` to an
`F`-assignment that satisfies a system of affine equations over `F₂` gives an `F₂`-assignment
that satisfies the same system, so satisfiability of binary affine constraints does not change
under scalar extension from `F₂` to `F`.

`τ` is built as a left inverse of the injection `a ↦ a • 1 : F₂ → F` (`LinearMap.toSpanSingleton`),
which exists because every injection of vector spaces over a field splits
(`LinearMap.exists_leftInverse_of_injective`).
-/

namespace UniqueGames
section
section

noncomputable section

local instance _root_.ForMathlib.ScalarExtension.instFactNatPrimeTwo_binaryRetraction : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩
open ForMathlib.ScalarExtension

variable (F : Type*) [Field F] [CharP F 2]

/-- The `ZMod 2`-algebra (hence module) structure on a characteristic-two field. -/
local instance _root_.ForMathlib.ScalarExtension.instAlgebraZModTwo : Algebra (ZMod 2) F := ZMod.algebra F 2

/-- The `F₂`-linear injection `a ↦ a • 1 : ZMod 2 → F`. -/
def _root_.ForMathlib.ScalarExtension.embedOne : ZMod 2 →ₗ[ZMod 2] F := LinearMap.toSpanSingleton (ZMod 2) F (1 : F)

theorem _root_.ForMathlib.ScalarExtension.embedOne_apply (a : ZMod 2) : embedOne F a = a • (1 : F) := rfl

theorem _root_.ForMathlib.ScalarExtension.embedOne_ker : (embedOne F).ker = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro a ha
  rw [embedOne_apply] at ha
  rcases smul_eq_zero.mp ha with h | h
  · exact h
  · exact absurd h one_ne_zero

/--
**Existence of a binary linear retraction.**  There is an `F₂`-linear map
`τ : F → F₂` with `τ(1) = 1`. -/
theorem _root_.ForMathlib.ScalarExtension.exists_binary_retraction :
    ∃ τ : F →ₗ[ZMod 2] ZMod 2, τ (1 : F) = 1 := by
  obtain ⟨τ, hτ⟩ := (embedOne F).exists_leftInverse_of_injective (embedOne_ker F)
  refine ⟨τ, ?_⟩
  have hfun := LinearMap.congr_fun hτ 1
  rw [LinearMap.id_coe, id_eq, LinearMap.comp_apply] at hfun
  rwa [embedOne_apply, one_smul] at hfun

end

end
end
end UniqueGames
