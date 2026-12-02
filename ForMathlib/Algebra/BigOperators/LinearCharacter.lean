import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Uniform averages of linear characters and kernel indicators

A fixed nontrivial additive character detects whether a linear
functional to a field is zero. Rank-nullity gives the uniform density
of the kernel of any linear map over a finite field.
-/

open Classical
open scoped BigOperators

namespace LinearMap

variable {K E V R : Type*} [Field K] [Field R] [CharZero R]
  [AddCommGroup E] [Module K E] [Fintype E]

/-- Averaging a nontrivial additive character after a linear functional
gives one when the functional vanishes and zero otherwise. -/
theorem expect_addChar_comp_eq_ite (ψ : AddChar K R) (hψ : ψ ≠ 0) (L : E →ₗ[K] K) :
    𝔼 x, ψ (L x) = if L = 0 then 1 else 0 := by
  classical
  by_cases hL : L = 0
  · subst L
    simp
  · rw [ite_eq_right hL]
    have hsurj : Function.Surjective L :=
      surjective_of_ne_zero_of_finrank_eq_one (K := K) (by simp) hL
    apply (AddChar.expect_eq_zero_iff_ne_zero (ψ := ψ.compAddMonoidHom L.toAddMonoidHom)).mpr
    intro h
    apply hψ
    ext y
    obtain ⟨x, rfl⟩ := hsurj y
    exact congrArg (fun χ : AddChar E R => χ x) h

/-- The uniform density of a linear map's kernel is the reciprocal
of the field size to the power of the rank. -/
theorem expect_kernel_indicator [Fintype K] [AddCommGroup V] [Module K V] [DecidableEq V]
    (L : E →ₗ[K] V) :
    (𝔼 x, if L x = 0 then (1 : R) else 0) =
      ((Fintype.card K : R) ^ Module.finrank K L.range)⁻¹ := by
  classical
  let _ := Fintype.ofFinite L.ker
  let e : {x : E // L x = 0} ≃ L.ker :=
    Equiv.subtypeEquivRight (fun x => (LinearMap.mem_ker (f := L)).symm)
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_boole, ← Fintype.card_subtype, Fintype.card_congr e,
    Module.card_eq_pow_finrank (K := K) (V := L.ker),
    Module.card_eq_pow_finrank (K := K) (V := E), Nat.cast_pow, Nat.cast_pow]
  rw [← L.finrank_range_add_finrank_ker, pow_add]
  have hq : (Fintype.card K : R) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

end LinearMap
