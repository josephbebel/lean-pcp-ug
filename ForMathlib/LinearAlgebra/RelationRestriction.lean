import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Restriction of a linear relation to a set of indices

If deleting a set of indices leaves a linearly independent family, a
linear relation is determined by its coefficients on the deleted indices.
-/

namespace ForMathlib

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
variable [Fintype ι] [DecidableEq ι]

/-- A relation among a finite family has at most as many degrees of freedom
as a set of indices whose deletion makes the family independent. -/
theorem finrank_ker_linearCombination_le_card_of_compl_linearIndependent
    (v : ι → V) (s : Finset ι)
    (h : LinearIndependent K (fun i : {i // i ∉ s} => v i.1)) :
    Module.finrank K (LinearMap.ker (Fintype.linearCombination K v)) ≤ s.card := by
  let restrict : LinearMap.ker (Fintype.linearCombination K v) →ₗ[K] (s → K) :=
    { toFun := fun c i => c.1 i.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective restrict := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro c hc
    have hzero (i : s) : c.1 i.1 = 0 := congrFun hc i
    have hsum : ∑ i, c.1 i • v i = 0 := by
      simpa only [LinearMap.mem_ker, Fintype.linearCombination_apply] using c.2
    have hcompl : (∑ i : {i // i ∉ s}, c.1 i.1 • v i.1) = 0 := by
      rw [← Finset.sum_subtype (Finset.univ \ s) (fun i => by simp) (fun i => c.1 i • v i)]
      refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).trans hsum
      have his : i ∈ s := by simpa using hi
      rw [hzero ⟨i, his⟩, zero_smul]
    have hright := Fintype.linearIndependent_iff.mp h (fun i => c.1 i.1) hcompl
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ s
    · exact hzero ⟨i, hi⟩
    · exact hright ⟨i, hi⟩
  simpa only [Module.finrank_pi, Fintype.card_coe] using
    LinearMap.finrank_le_finrank_of_injective (f := restrict) hinj

end ForMathlib
