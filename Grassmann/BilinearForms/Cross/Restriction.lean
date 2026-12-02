import Grassmann.BilinearForms.Phase.AffineRestriction

/-!
# Linear restrictions of generalized crosses

This file proves that restricting a generalized cross on `F₂^{p×q}` to a linear family
`X ↦ X Vᵀ` (`affineRestriction` with base point `0`) gives a generalized cross on `F₂^{p×d}`
(`Cross.exists_eq_affineRestriction_zero`), so the restriction again has no Fourier mass at
rank `≥ 2`. A mixed cross may degenerate to a pure row or column sketch when its column
direction `v` pulls back to zero.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- The column direction `Vᵀ v ∈ F₂^d` induced by `v ∈ F₂^q` on the restricted column space. -/
def restrictedColumnDirection {q d : ℕ} (V : MatrixSpace q d) (v : Fin q → F2) :
    Fin d → F2 :=
  columnReadout V.transpose v

/-- Column readout commutes with right multiplication by the transpose of the restriction
matrix. -/
theorem columnReadout_mul_transpose {p q d : ℕ} (X : MatrixSpace p d)
    (V : MatrixSpace q d) (v : Fin q → F2) :
    columnReadout (X * V.transpose) v =
      columnReadout X (restrictedColumnDirection V v) := by
  ext i
  simp only [columnReadout_apply, Matrix.mul_apply, Matrix.transpose_apply,
    restrictedColumnDirection, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The functional `⟨v, ·⟩` pulls back along `rowMulTranspose V` to the functional
`⟨restrictedColumnDirection V v, ·⟩`. -/
theorem dotProduct_rowMulTranspose {q d : ℕ} (V : MatrixSpace q d)
    (v : Fin q → F2) (z : Fin d → F2) :
    dotProduct v (rowMulTranspose V z) =
      dotProduct (restrictedColumnDirection V v) z := by
  unfold dotProduct rowMulTranspose restrictedColumnDirection
  simp only [columnReadout_apply, Matrix.transpose_apply, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- If the pulled-back column direction is nonzero, the restriction of a mixed cross to
`X ↦ X Vᵀ` is the mixed cross with the same row direction, the pulled-back column direction and
the pulled-back row label. -/
theorem Cross.affineRestriction_zero_mixedCross_eq
    {p q d : ℕ} (u : Fin p → F2) (v : Fin q → F2) (hu : u ≠ 0) (hv : v ≠ 0)
    (σ : F2) (φ : (Fin q → F2) → Sign) (ψ : (Fin p → F2) → Sign)
    (V : MatrixSpace q d) (hv' : restrictedColumnDirection V v ≠ 0)
    (X : MatrixSpace p d) :
    affineRestriction (fun T => Cross.mixedCross u v hu hv σ φ ψ T) 0 V X =
      Cross.mixedCross u (restrictedColumnDirection V v) hu hv' σ
        (fun z => φ (rowMulTranspose V z)) ψ X := by
  simp only [Cross.eval, affineRestriction, zero_add]
  rw [rowReadout_mul_transpose, columnReadout_mul_transpose,
    dotProduct_rowMulTranspose]

/-- Every restriction of a generalized cross to a linear family `X ↦ X Vᵀ` is again a
generalized cross. When the column direction of a mixed cross restricts to zero, the restriction
is a pure row or pure column sketch according to the branch bit `σ`. -/
theorem Cross.exists_eq_affineRestriction_zero {p q d : ℕ}
    (G : Cross p q) (V : MatrixSpace q d) :
    ∃ H : Cross p d, ∀ X : MatrixSpace p d,
      H X = affineRestriction (fun T => G T) 0 V X := by
  cases G with
  | rowSketch u φ =>
      refine ⟨Cross.rowSketch u (fun z => φ (rowMulTranspose V z)), ?_⟩
      intro X
      simp [affineRestriction, rowReadout_mul_transpose]
  | columnSketch v ψ =>
      refine ⟨Cross.columnSketch (restrictedColumnDirection V v) ψ, ?_⟩
      intro X
      simp [affineRestriction, columnReadout_mul_transpose]
  | mixedCross u v hu hv σ φ ψ =>
      let v' := restrictedColumnDirection V v
      by_cases hv' : v' = 0
      · rcases f2_eq_zero_or_one σ with hσ | hσ
        · refine ⟨Cross.rowSketch u (fun z => φ (rowMulTranspose V z)), ?_⟩
          intro X
          change restrictedColumnDirection V v = 0 at hv'
          have hbranch : dotProduct v (rowReadout u (X * V.transpose)) = σ := by
            rw [rowReadout_mul_transpose, dotProduct_rowMulTranspose, hv', hσ]
            simp
          unfold affineRestriction
          simp only [zero_add]
          rw [Cross.mixedCross_apply_of_branch_eq u v hu hv σ φ ψ _ hbranch]
          simp [rowReadout_mul_transpose]
        · refine ⟨Cross.columnSketch (0 : Fin d → F2) ψ, ?_⟩
          intro X
          change restrictedColumnDirection V v = 0 at hv'
          have hbranch : dotProduct v (rowReadout u (X * V.transpose)) ≠ σ := by
            rw [rowReadout_mul_transpose, dotProduct_rowMulTranspose, hv', hσ]
            simp
          unfold affineRestriction
          simp only [zero_add]
          rw [Cross.mixedCross_apply_of_branch_ne u v hu hv σ φ ψ _ hbranch]
          simp [columnReadout_mul_transpose, hv']
      · refine ⟨Cross.mixedCross u v' hu hv' σ
          (fun z => φ (rowMulTranspose V z)) ψ, ?_⟩
        intro X
        exact (Cross.affineRestriction_zero_mixedCross_eq
          u v hu hv σ φ ψ V hv' X).symm

/-- The restriction of a generalized cross to a linear family `X ↦ X Vᵀ` has no Fourier mass at
rank `≥ 2`. -/
theorem Cross.highRankTail_affineRestriction_zero_eq_zero
    {p q d : ℕ} (G : Cross p q) (V : MatrixSpace q d) :
    highRankTail
        (fun X : MatrixSpace p d =>
          ((affineRestriction (fun T => G T) 0 V X : Sign) : ℝ)) = 0 := by
  obtain ⟨H, hH⟩ := G.exists_eq_affineRestriction_zero V
  have hfun :
      (fun X : MatrixSpace p d =>
          ((affineRestriction (fun T => G T) 0 V X : Sign) : ℝ)) =
        fun X => ((H X : Sign) : ℝ) := by
    funext X
    rw [← hH X]
  rw [hfun]
  exact H.highRankTail_eq_zero

end
end Grassmann.BilinearForms
