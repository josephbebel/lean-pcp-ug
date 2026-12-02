import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Finite support reindexing

A finite sum supported on the range of an injection can be summed directly
over the injection's source.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open scoped BigOperators

/-- If `weight` vanishes outside the range of the injection `embedding`, then the sum of `weight`
equals the sum of `weight ∘ embedding`. -/
theorem MainTheorem.Eq30.sum_eq_sum_comp_of_injective_of_support
    {Source Target M : Type*}
    [Fintype Source] [Fintype Target]
    [DecidableEq Source] [DecidableEq Target]
    [AddCommMonoid M]
    (embedding : Source → Target) (hinjective : Function.Injective embedding)
    (weight : Target → M)
    (hsupport : ∀ target, weight target ≠ 0 →
      ∃ source, embedding source = target) :
    (∑ target, weight target) = ∑ source, weight (embedding source) := by
  classical
  calc
    (∑ target, weight target) =
        ∑ target ∈ Finset.image embedding Finset.univ, weight target := by
      symm
      apply Finset.sum_subset
      · exact Finset.image_subset_iff.mpr fun _ _ => Finset.mem_univ _
      · intro target _ hoffImage
        by_contra hnonzero
        obtain ⟨source, hsource⟩ := hsupport target hnonzero
        apply hoffImage
        exact Finset.mem_image.mpr ⟨source, Finset.mem_univ source, hsource⟩
    _ = ∑ source, weight (embedding source) := by
      rw [Finset.sum_image]
      exact hinjective.injOn

end Grassmann.Pseudorandom
