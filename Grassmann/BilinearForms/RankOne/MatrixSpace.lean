import ForMathlib.LinearAlgebra.Matrix.RankOneSubspaces
import Grassmann.BilinearForms.PhaseKernel.FiberProductUniformity
import Grassmann.BilinearForms.RankOne.Reindex
import Grassmann.BilinearForms.Localization.RowSlice

/-!
# Linear spaces of rank-one binary matrices

This file proves that the sum of two nonzero binary outer products with distinct left and distinct
right factors has rank at least two, and deduces that a nonzero linear space of binary matrices of
rank at most one has a common nonzero left factor or a common nonzero right factor. This is the
matrix input to the `9/16` eigenvalue bound for the rank-one tensor walk
(`Grassmann.BilinearForms.PartitionRank.Spectrum`).
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- The sum of two nonzero binary outer products with distinct left and right
factors has matrix rank at least two. -/
theorem rank_outerProduct_add_outerProduct_ge_two
    {p q : ℕ} (u x : NonzeroVector p) (v y : NonzeroVector q)
    (hux : u ≠ x) (hvy : v ≠ y) :
    2 ≤ (outerProduct u.1 v.1 + outerProduct x.1 y.1).rank := by
  have independent {d : ℕ} (a b : NonzeroVector d) (hab : a ≠ b) :
      LinearIndependent F2 (![a.val, b.val] : Fin 2 → Fin d → F2) := by
    apply linearIndependent_fin2.mpr
    refine ⟨b.property, ?_⟩
    intro c hc
    change c • b.val = a.val at hc
    rcases f2_eq_zero_or_one c with rfl | rfl
    · exact a.property (by simpa using hc.symm)
    · exact hab (Subtype.ext (by simpa using hc.symm))
  exact (Matrix.rank_vecMulVec_add_of_independent
    (independent u x hux) (independent v y hvy)).ge

/-- A nonzero binary linear matrix space consisting entirely of matrices of
rank at most one has a common nonzero left factor or a common nonzero right
factor. -/
theorem exists_common_factor_of_forall_rank_le_one
    {p q : ℕ} (S : Submodule F2 (MatrixSpace p q)) (hS : S ≠ ⊥)
    (hrank : ∀ A ∈ S, A.rank ≤ 1) :
    (∃ u : NonzeroVector p, ∀ A ∈ S,
      ∃ y : Fin q → F2, A = outerProduct u.1 y) ∨
    (∃ v : NonzeroVector q, ∀ A ∈ S,
      ∃ x : Fin p → F2, A = outerProduct x v.1) := by
  rcases Matrix.exists_common_factor_of_forall_rank_le_one S hS hrank with
    ⟨u, hu, h⟩ | ⟨v, hv, h⟩
  · refine Or.inl ⟨⟨u, hu⟩, fun A hA => ?_⟩
    obtain ⟨y, hy⟩ := h hA
    exact ⟨y, hy.symm⟩
  · refine Or.inr ⟨⟨v, hv⟩, fun A hA => ?_⟩
    obtain ⟨x, hx⟩ := h hA
    exact ⟨x, hx.symm⟩

end
end Grassmann.BilinearForms
