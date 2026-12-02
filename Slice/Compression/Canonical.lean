import Mathlib.Algebra.BigOperators.Group.Finset.Indicator
import Mathlib.Data.Finset.Image
import Mathlib.Basic.SetLike.Basic
import Mathlib.Data.Fintype.Powerset
import Slice.Basic

/-!
# Canonical representatives for an `(i,j)`-compression

The map `compressFn`, which sends each slice of a family `U` to its image under the
`(i,j)`-compression of `U`, and its injectivity on `U`.
-/

noncomputable section

namespace Slice
variable [DecidableEq (Fin n)]
/-- The canonical representative of a slice `S ∈ U` after the `(i,j)`-compression of `U`.

Returns `S` itself if `Slice.shift i j S ∈ U` (the slice is "pinned" by its partner),
otherwise returns `Slice.shift i j S`. This function is injective on `U` (`compressFn_inj`) and its
image is `compressStep i j U` (`compressStep_eq_image`). -/
def compressFn (i j : Fin n) (hij : i < j) (U : Finset (Slice n m))
    (S : Slice n m) : Slice n m :=
  if Slice.shift i j hij S ∈ U then S
  else Slice.shift i j hij S

lemma compressFn_inj (i j : Fin n) (hij : i < j) (U : Finset (Slice n m)) :
    Set.InjOn (fun S => compressFn i j hij U S) U := by
  classical
  intro S₁ hS₁ S₂ hS₂ hEq
  by_cases hx₁ :
      Slice.shift i j hij S₁ ∈ U
  · by_cases hx₂ :
        Slice.shift i j hij S₂ ∈ U
    · simpa [compressFn, hx₁, hx₂] using hEq
    · have hEq' :
        S₁ = Slice.shift i j hij S₂ := by
        simpa [compressFn, hx₁, hx₂] using hEq
      have : Slice.shift i j hij S₂ ∈ U :=
        by simpa [hEq'] using hS₁
      exact (hx₂ this).elim
  · by_cases hx₂ :
        Slice.shift i j hij S₂ ∈ U
    · have hEq' :
        Slice.shift i j hij S₁ = S₂ := by
        simpa [compressFn, hx₁, hx₂] using hEq
      have : Slice.shift i j hij S₁ ∈ U :=
        by simpa [hEq'] using hS₂
      exact (hx₁ this).elim
    · have hshift :
        Slice.shift i j hij S₁
          = Slice.shift i j hij S₂ := by
        simpa [compressFn, hx₁, hx₂] using hEq
      have hcond₁ : j ∈ (S₁ : Finset _) ∧ i ∉ (S₁ : Finset _) := by
        by_contra h'
        have : Slice.shift i j hij S₁ = S₁ :=
          Slice.shift_of_not_applicable (S:=S₁) h'
        have : Slice.shift i j hij S₁ ∈ U := by
          simpa [this] using hS₁
        exact hx₁ this
      have hcond₂ : j ∈ (S₂ : Finset _) ∧ i ∉ (S₂ : Finset _) := by
        by_contra h'
        have : Slice.shift i j hij S₂ = S₂ :=
          Slice.shift_of_not_applicable (S:=S₂) h'
        have : Slice.shift i j hij S₂ ∈ U := by
          simpa [this] using hS₂
        exact hx₂ this
      exact Slice.shift_injective_applicable
        (S₁:=S₁) (S₂:=S₂) hcond₁ hcond₂ hshift

end Slice
