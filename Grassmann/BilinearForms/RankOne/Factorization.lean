import Mathlib.LinearAlgebra.Matrix.Rank
import Grassmann.BilinearForms.Basic

/-!
# Rank-one factorization over `F₂`

This file proves that every outer product `u vᵀ` has rank at most one and, conversely, that every
nonzero binary matrix of rank at most one is an outer product of two nonzero vectors. Over `F₂` the
only scalars are zero and one, so every column of such a matrix is either zero or a fixed nonzero
column. The converse is used to regroup the rank-one Fourier frequencies by rulings (Lemma 2.1 of
"Dimension-Free Stability of Boolean Degree One on Binary Bilinear Forms Graphs").
-/

noncomputable section

namespace Grassmann.BilinearForms
section

theorem outerProduct_eq_vecMulVec {p q : ℕ} (u : Fin p → F2) (v : Fin q → F2) :
    outerProduct u v = Matrix.vecMulVec u v := by
  rfl

/-- Every outer-product frequency has matrix rank at most one. -/
theorem rank_outerProduct_le_one {p q : ℕ} (u : Fin p → F2) (v : Fin q → F2) :
    (outerProduct u v).rank ≤ 1 := by
  rw [outerProduct_eq_vecMulVec]
  exact Matrix.rank_vecMulVec_le u v

/-- Every nonzero binary matrix of rank at most one is an outer product `u vᵀ` of two nonzero
vectors. -/
theorem exists_outerProduct_eq_of_rank_le_one {p q : ℕ} (A : MatrixSpace p q)
    (hA : A ≠ 0) (hRank : A.rank ≤ 1) :
    ∃ (u : Fin p → F2) (v : Fin q → F2), u ≠ 0 ∧ v ≠ 0 ∧ A = outerProduct u v := by
  classical
  have hentry : ∃ i j, A i j ≠ 0 := by
    by_contra h
    push Not at h
    apply hA
    ext i j
    exact h i j
  rcases hentry with ⟨i₀, j₀, hij⟩
  let S : Submodule F2 (Fin p → F2) := LinearMap.range A.mulVecLin
  let u : Fin p → F2 := A.col j₀
  have hu : u ≠ 0 := by
    intro hu0
    have := congrFun hu0 i₀
    exact hij this
  have hcolS : ∀ j, A.col j ∈ S := by
    intro j
    change A.col j ∈ LinearMap.range A.mulVecLin
    rw [Matrix.range_mulVecLin]
    exact Submodule.subset_span ⟨j, rfl⟩
  have huS : u ∈ S := hcolS j₀
  have hfinS : Module.finrank F2 S = 1 := by
    have hupper : Module.finrank F2 S ≤ 1 := by
      change Module.finrank F2 (LinearMap.range A.mulVecLin) ≤ 1
      rw [Matrix.finrank_range_mulVecLin]
      exact hRank
    have hspan : Submodule.span F2 {u} ≤ S := by
      rw [Submodule.span_le, Set.singleton_subset_iff]
      exact huS
    have hlower : 1 ≤ Module.finrank F2 S := by
      calc
        1 = Module.finrank F2 (Submodule.span F2 {u}) := (finrank_span_singleton hu).symm
        _ ≤ Module.finrank F2 S := Submodule.finrank_mono hspan
    omega
  have hcolumn : ∀ j, A.col j = 0 ∨ A.col j = u := by
    intro j
    let uS : S := ⟨u, huS⟩
    let colS : S := ⟨A.col j, hcolS j⟩
    have huS_ne : uS ≠ 0 := by
      intro hzero
      apply hu
      exact congrArg Subtype.val hzero
    rcases exists_smul_eq_of_finrank_eq_one hfinS huS_ne colS with ⟨c, hc⟩
    rcases f2_eq_zero_or_one c with rfl | rfl
    · left
      simpa [colS, uS] using (congrArg Subtype.val hc).symm
    · right
      simpa [colS, uS] using (congrArg Subtype.val hc).symm
  let v : Fin q → F2 := fun j => if A.col j = u then 1 else 0
  have hv : v ≠ 0 := by
    intro hv0
    have hvj := congrFun hv0 j₀
    simp [v, u] at hvj
  refine ⟨u, v, hu, hv, ?_⟩
  ext i j
  rcases hcolumn j with hzero | huCol
  · have hne : A.col j ≠ u := by
      intro heq
      apply hu
      rw [← heq, hzero]
    have hijzero : A i j = 0 := congrFun hzero i
    simp [outerProduct, v, hne, hijzero]
  · have hijEq : A i j = u i := congrFun huCol i
    simp [outerProduct, v, huCol, hijEq]

end
end Grassmann.BilinearForms
