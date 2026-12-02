import UniqueGames.EldanMoshkovitz.FixedDegree.Three

/-!
# The lower level of the degree-one defect

Part of §6 of Eldan–Moshkovitz, *Reduction From Non-Unique Games To Boolean Unique Games* (ECCC
TR20-093). For source degree `k = 1`, the only level of `levelDefect 1 f A` below the top is the
constant level `r = 0`. The degree-one part of `f` is odd, and restriction along the linear map
`A` preserves oddness, so its constant Hermite coefficient vanishes for every frame `A`. Hence the
lower level of the degree-one defect is zero for every measure `ν` and every `f`
(`lintegral_lower_level_one_frame_eq_zero`); neither the frame law nor `0`-homogeneity is used.
-/

open scoped BigOperators InnerProductSpace ENNReal
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix
open Gaussian.Hermite

namespace UniqueGames.EldanMoshkovitz

noncomputable section

lemma levelProjL2_zero_restrictPoly_levelTruncMv_one {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (f : (Fin n → ℝ) → ℝ) :
    levelProjL2 (n := m) 0
        (mvL2 (restrictPoly A (levelTruncMv (n := n) 1 f))) = 0 := by
  rw [levelProjL2_apply]
  apply Finset.sum_eq_zero
  intro α hα
  have hcoeff :
      Gaussian.hermiteCoeff (n := m)
        (mvEval (restrictPoly A (levelTruncMv (n := n) 1 f))) α = 0 := by
    apply hermiteCoeff_eq_zero_of_even_of_antisymm
      (mvEval (restrictPoly A (levelTruncMv (n := n) 1 f)))
      (memLp_mvEval (restrictPoly A (levelTruncMv (n := n) 1 f)))
    · exact Filter.Eventually.of_forall
        (mvEval_restrictPoly_levelTruncMv_neg_of_odd A f (by decide))
    · have hdeg : Gaussian.multiDegree (n := m) α = 0 :=
        mem_levelMultiIndexFinset_iff.1 hα
      rw [hdeg]
      exact ⟨0, by norm_num⟩
  have hinner :
      ⟪Gaussian.hermiteL2 (n := m) α,
        mvL2 (restrictPoly A (levelTruncMv (n := n) 1 f))⟫_ℝ = 0 := by
    calc
      _ = Gaussian.hermiteCoeff (n := m)
          (mvEval (restrictPoly A (levelTruncMv (n := n) 1 f))) α := by
        symm
        exact hermiteCoeff_eq_inner_hermiteL2_toLp
          (mvEval (restrictPoly A (levelTruncMv (n := n) 1 f)))
          (memLp_mvEval (restrictPoly A (levelTruncMv (n := n) 1 f))) α
      _ = 0 := hcoeff
  simp [hinner]

lemma norm_sq_lower_levelProjL2_levelDefect_one {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (f : (Fin n → ℝ) → ℝ)
    (hres : MemLp (restrictFun A f) 2 (gaussianPi m)) :
    ∑ r ∈ Finset.range 1,
        ‖levelProjL2 (n := m) r (levelDefect 1 f A hres)‖ ^ 2 = 0 := by
  rw [show (∑ r ∈ Finset.range 1,
        ‖levelProjL2 (n := m) r (levelDefect 1 f A hres)‖ ^ 2) =
      ‖levelProjL2 (n := m) 0 (levelDefect 1 f A hres)‖ ^ 2 by
    rw [Finset.sum_range_succ]
    simp]
  rw [levelProjL2_levelDefect_of_lt (by omega) f A hres]
  rw [levelProjL2_zero_restrictPoly_levelTruncMv_one]
  simp

/-- **The lower level of the degree-one defect vanishes**: for every measure `ν` on frames and every
`f`, `∫⁻ ‖(levelDefect 1 f A)^{=0}‖² dν = 0`. -/
theorem lintegral_lower_level_one_frame_eq_zero {m n : ℕ}
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ))
    (f : (Fin n → ℝ) → ℝ)
    (hres : ∀ A : Matrix (Fin m) (Fin n) ℝ,
      MemLp (restrictFun A f) 2 (gaussianPi m)) :
    ∫⁻ A, ENNReal.ofReal
        (∑ r ∈ Finset.range 1,
          ‖levelProjL2 (n := m) r (levelDefect 1 f A (hres A))‖ ^ 2) ∂ν = 0 := by
  calc
    ∫⁻ A, ENNReal.ofReal
        (∑ r ∈ Finset.range 1,
          ‖levelProjL2 (n := m) r (levelDefect 1 f A (hres A))‖ ^ 2) ∂ν =
        ∫⁻ _ : Matrix (Fin m) (Fin n) ℝ, 0 ∂ν := by
      apply lintegral_congr
      intro A
      rw [norm_sq_lower_levelProjL2_levelDefect_one A f (hres A)]
      simp
    _ = 0 := by simp

end
end UniqueGames.EldanMoshkovitz
