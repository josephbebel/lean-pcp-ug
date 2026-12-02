import Grassmann.BilinearForms.Fiber.Cofactor.FixedCofactorShiftEnergy

/-! Part I, Theorem 5.2: actual cofactor-cell coefficients at cutoff five. -/

noncomputable section
namespace Grassmann.BilinearForms
open Grassmann.BilinearForms Boolean AffineStrips Classical

/-- The literal cell coefficient is the original complete softened strip
coefficient under its actual cofactor guard. Zero labels and zero residual
cofactors are killed by the cutoff, with no rank assumption on B. -/
theorem tensorFourierCoeff_fixedCofactorSoftCell_eq_complete {p q r : ℕ}
    (B : MatrixSpace q r) (a : Fin p → F2) (b : NonzeroVector q)
    (f : TensorSpace p q r → ℝ) (A : TensorSpace p q r) :
    tensorFourierCoeff (fixedCofactorSoftCell B a b f) A =
      if (∃ C, A = tensorOfU a B + tensorOfV b.val C) then
        tensorFourierCoeff (elevatedSoftTensorProjection 5 Finset.univ
          (tensorSubmoduleProjection (tensorStrip a b.val) f)) A else 0 := by
  rw [fixedCofactorSoftCell, tensorFourierCoeff_elevatedSoftTensorProjection,
    tensorFourierCoeff_fixedCofactorCell]
  simp only [Finset.mem_univ, ite_true]
  simp_rw [tensorFourierCoeff_elevatedSoftTensorProjection,
    tensorFourierCoeff_tensorSubmoduleProjection]
  simp only [Finset.mem_univ, ite_true]
  by_cases hm : tensorRankCutoffMultiplier 5 A = 0
  · simp [hm]
  have hnrow : A ∉ tensorStrip a 0 := by
    intro hA
    obtain ⟨D, rfl⟩ := (mem_tensorStrip_row_iff _ _).mp hA
    apply hm
    apply tensorRankCutoffMultiplier_low
    left
    rw [tensorFlattenU_tensorOfU]
    exact (rank_outerProduct_le_one _ _).trans (by norm_num)
  have hncol : A ∉ tensorStrip 0 b.val := by
    intro hA
    obtain ⟨D, rfl⟩ := (mem_tensorStrip_column_iff _ _).mp hA
    apply hm
    apply tensorRankCutoffMultiplier_low
    right; left
    rw [tensorFlattenV_tensorOfV]
    exact (rank_outerProduct_le_one _ _).trans (by norm_num)
  have hself (X : TensorSpace p q r) : X + X = 0 := by
    ext i j k
    exact f2_add_self _
  have hguard : (A + tensorOfU a B ∈ tensorStrip 0 b.val) ↔
      ∃ C, A = tensorOfU a B + tensorOfV b.val C := by
    rw [mem_tensorStrip_column_iff]
    constructor
    · rintro ⟨C, hC⟩
      refine ⟨C, ?_⟩
      rw [← hC, add_left_comm, hself, add_zero]
    · rintro ⟨C, rfl⟩
      refine ⟨C, ?_⟩
      rw [add_right_comm, hself, zero_add]
  by_cases hg : ∃ C, A = tensorOfU a B + tensorOfV b.val C
  · obtain ⟨C, hC⟩ := hg
    have hstrip : A ∈ tensorStrip a b.val := ⟨B, C, hC⟩
    have ha : a ≠ 0 := by
      intro ha
      apply hncol
      rw [ha] at hstrip
      exact hstrip
    have hne : A ≠ tensorOfU a B := by
      intro h
      exact hnrow ((mem_tensorStrip_row_iff _ _).mpr ⟨B, h⟩)
    simp [ha, hne, hguard.mpr ⟨C, hC⟩, hstrip, show ∃ C, A =
      tensorOfU a B + tensorOfV b.val C from ⟨C, hC⟩]
  · have hng : A + tensorOfU a B ∉ tensorStrip 0 b.val :=
      fun h => hg (hguard.mp h)
    simp [hg, hng]

/-- A surviving coefficient of the complete softened strip has a nonzero
first label; the zero-label strip is a single low-rank column. -/
theorem elevatedCompleteStrip_coefficient_ne_zero_label {p q r : ℕ}
    (a : Fin p → F2) (b : NonzeroVector q) (f : TensorSpace p q r → ℝ)
    (A : TensorSpace p q r)
    (h : tensorFourierCoeff (elevatedSoftTensorProjection 5 Finset.univ
      (tensorSubmoduleProjection (tensorStrip a b.val) f)) A ≠ 0) : a ≠ 0 := by
  intro ha
  rw [tensorFourierCoeff_elevatedSoftTensorProjection,
    tensorFourierCoeff_tensorSubmoduleProjection] at h
  simp only [Finset.mem_univ, ite_true] at h
  have hm := (mul_ne_zero_iff.mp h).1
  have hs : A ∈ tensorStrip a b.val := by
    by_contra hn
    simp [hn] at h
  rw [ha] at hs
  obtain ⟨C, rfl⟩ := (mem_tensorStrip_column_iff _ _).mp hs
  apply hm
  apply tensorRankCutoffMultiplier_low
  right; left
  rw [tensorFlattenV_tensorOfV]
  exact (rank_outerProduct_le_one _ _).trans (by norm_num)

end Grassmann.BilinearForms
