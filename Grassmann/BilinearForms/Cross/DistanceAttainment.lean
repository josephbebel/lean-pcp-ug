import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Grassmann.BilinearForms.Cross.FourierLowerBound

/-!
# Attainment of generalized-cross distance

For fixed finite matrix dimensions there are finitely many generalized crosses, so the infimum
defining `generalizedCrossDistance` is a minimum, attained by one cross.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- The signs `±1` correspond to booleans, `1 ↦ true`; used to make `Sign` a `Fintype`. -/
private def signEquivBool : Sign ≃ Bool where
  toFun x := x.1 = 1
  invFun b := if b then ⟨1, Or.inr rfl⟩ else ⟨-1, Or.inl rfl⟩
  left_inv x := by
    apply Subtype.ext
    rcases x.2 with hx | hx
    · norm_num [hx]
    · simp [hx]
  right_inv b := by
    cases b <;> norm_num

local instance signFintype : Fintype Sign :=
  Fintype.ofEquiv Bool signEquivBool.symm

/-- On a finite matrix space, some generalized cross realizes the minimum
Hamming distance to the generalized-cross class. -/
theorem exists_cross_realizing_generalizedCrossDistance {p q : ℕ}
    (g : MatrixSpace p q → Sign) :
    ∃ G : Cross p q,
      hammingDistance g (fun T ↦ G T) = generalizedCrossDistance g := by
  let errors : Set ℝ :=
    Set.range fun G : Cross p q ↦ hammingDistance g (fun T ↦ G T)
  let allErrors : Set ℝ :=
    Set.range fun h : MatrixSpace p q → Sign ↦ hammingDistance g h
  have hallErrorsFinite : allErrors.Finite := Set.finite_range _
  have herrorsSubset : errors ⊆ allErrors := by
    rintro d ⟨G, rfl⟩
    exact ⟨fun T ↦ G T, rfl⟩
  have herrorsFinite : errors.Finite :=
    hallErrorsFinite.subset herrorsSubset
  have hminimum : sInf errors ∈ errors :=
    (generalizedCrossDistance_wellFounded g).1.csInf_mem herrorsFinite
  obtain ⟨G, hG⟩ := hminimum
  refine ⟨G, ?_⟩
  unfold generalizedCrossDistance
  exact hG

end
end Grassmann.BilinearForms
