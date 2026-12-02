import UniqueGames.ConstantRegime.Triangle.Verifier.RawCompleteness
import ForMathlib.Analysis.SpecialFunctions.SqrtBounds

/-!
# UniqueGames.ConstantRegime.Triangle.Verifier.AlignedLabel

Algebraic endpoint of the edge-soundness discussion for the concrete triangle verifier.

This file isolates the final pigeonhole step: a lower bound on the aligned code-line correlation
sum yields one concrete aligned label carrying quantitative mass at both endpoints.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

section TriangleEdgePigeonhole

theorem exists_aligned_label_of_sum_ge
    (σ : Equiv.Perm (Fin 3))
    (mu mv : Fin 3 → ℝ)
    (ε : ℝ)
    (hε :
      ε ≤
        ∑ i : Fin 3, Real.sqrt (mu i * mv (σ i))) :
    ∃ i : Fin 3,
      ε / 3 ≤ Real.sqrt (mu i * mv (σ i)) := by
  classical
  have hsum :
      ∑ i : Fin 3, Real.sqrt (mu i * mv (σ i))
        =
      Real.sqrt (mu 0 * mv (σ 0))
        + Real.sqrt (mu 1 * mv (σ 1))
        + Real.sqrt (mu 2 * mv (σ 2)) := by
    rw [Fin.sum_univ_three]
  by_cases h0 : ε / 3 ≤ Real.sqrt (mu 0 * mv (σ 0))
  · exact ⟨0, h0⟩
  by_cases h1 : ε / 3 ≤ Real.sqrt (mu 1 * mv (σ 1))
  · exact ⟨1, h1⟩
  refine ⟨2, ?_⟩
  have h0' : Real.sqrt (mu 0 * mv (σ 0)) < ε / 3 := by
    linarith
  have h1' : Real.sqrt (mu 1 * mv (σ 1)) < ε / 3 := by
    linarith
  rw [hsum] at hε
  linarith

theorem exists_aligned_label_with_sq_mass
    (σ : Equiv.Perm (Fin 3))
    (mu mv : Fin 3 → ℝ)
    (hmu : ∀ i : Fin 3, 0 ≤ mu i)
    (hmv : ∀ i : Fin 3, 0 ≤ mv i)
    (hmu_le_one : ∀ i : Fin 3, mu i ≤ 1)
    (hmv_le_one : ∀ i : Fin 3, mv i ≤ 1)
    (ε : ℝ)
    (hε_nonneg : 0 ≤ ε)
    (hε :
      ε ≤
        ∑ i : Fin 3, Real.sqrt (mu i * mv (σ i))) :
    ∃ i : Fin 3,
      (ε / 3) ^ 2 ≤ mu i ∧
      (ε / 3) ^ 2 ≤ mv (σ i) := by
  obtain ⟨i, hi⟩ := exists_aligned_label_of_sum_ge (σ := σ) (mu := mu) (mv := mv) (ε := ε) hε
  refine ⟨i, ?_, ?_⟩
  · exact ForMathlib.sq_le_left_factor_of_le_sqrt_product
      (hmu i) (hmv (σ i)) (hmv_le_one (σ i))
      (div_nonneg hε_nonneg (by norm_num)) hi
  · exact ForMathlib.sq_le_right_factor_of_le_sqrt_product
      (hmu i) (hmu_le_one i) (hmv (σ i))
      (div_nonneg hε_nonneg (by norm_num)) hi

end TriangleEdgePigeonhole

end

end UniqueGames.ConstantRegime
