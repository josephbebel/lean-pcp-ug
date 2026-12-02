import Grassmann.BilinearForms.Stage24.GapPinning
import Grassmann.BilinearForms.Stage24.SingleActiveAssembly

/-!
# Row width two: models of inactive ruling components

A function `F` on `F₂^q` is inactive for a nonzero `v` when its derivative energy
`E (F(x + t) - F x)²` is at most `4κ` for every `t` with `v ⬝ t = 0`. By the half-variance identity
such an `F` has mean squared distance at most `2κ` from its two-half conditional average, an affine
Walsh function `a + β (-1)^{v ⬝ x}` with `a = E F` (`exists_affineWalshModel_of_inactive`). If, in
addition, the derivatives of `F` in the directions `t` with `v ⬝ t = 1` are close to `{-1, 1}` (the
odd-phase conclusion of `phaseTypeLemma`), gap pinning gives
`|2|β| - 1| ≤ √110 η + 2 √(2κ)` (`exists_pinnedAffineWalshModel_of_inactive`).
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- The two-half conditional average of `F` has the same mean as `F`. -/
theorem avg_twoHalfAverageApproximation_eq_avg {q : ℕ} (v : NonzeroVector q)
    (F : (Fin q → F2) → ℝ) :
    Probability.avg (twoHalfAverageApproximation v.1 F) = Probability.avg F := by
  rw [← show halfAverageApproximation v.1 F = twoHalfAverageApproximation v.1 F by
    funext x
    exact halfAverageApproximation_eq_twoHalfAverageApproximation v.1 F x]
  rw [← show subgroupAverage (DotKernel v.1) F = halfAverageApproximation v.1 F by
    funext x
    exact subgroupAverage_dotKernel_eq_halfAverageApproximation v.1 F x]
  unfold subgroupAverage
  calc
    Probability.avg (fun x ↦ Probability.avg (fun t : DotKernel v.1 ↦ F (x + t.1))) =
        Probability.avg (fun t : DotKernel v.1 ↦ Probability.avg (fun x ↦ F (x + t.1))) :=
      Probability.avg_avg_comm _
    _ = Probability.avg (fun _t : DotKernel v.1 ↦ Probability.avg F) := by
      apply Probability.avg_eq_of_const
      intro t
      exact avg_add_right t.1 F
    _ = Probability.avg F := Probability.avg_const _

/-- If the two-half conditional average of `F` equals `a + beta * (-1)^{v ⬝ x}`, then `a` is the
mean of `F`. -/
theorem affineWalsh_offset_eq_avg_of_twoHalf {q : ℕ} (v : NonzeroVector q)
    (F : (Fin q → F2) → ℝ) (a beta : ℝ)
    (hmodel : ∀ x, twoHalfAverageApproximation v.1 F x =
      affineWalshModel a beta v.1 x) :
    a = Probability.avg F := by
  have hcharacter := avg_f2Sign_dotProduct_eq_zero v.1 v.2
  calc
    a = Probability.avg (fun x : Fin q → F2 ↦ affineWalshModel a beta v.1 x) := by
      unfold affineWalshModel
      rw [Probability.avg_const_add, Probability.avg_mul_left, hcharacter]
      ring
    _ = Probability.avg (twoHalfAverageApproximation v.1 F) := by
      apply congrArg Probability.avg
      funext x
      exact (hmodel x).symm
    _ = Probability.avg F := avg_twoHalfAverageApproximation_eq_avg v F

/-- The distance to `{-1, 1}` (`phaseTypeSignDistance`) equals the nearest-sign distance
`distanceToSign`. -/
theorem phaseTypeSignDistance_eq_distanceToSign (r : ℝ) :
    phaseTypeSignDistance r = distanceToSign r := by
  by_cases hr : 0 ≤ r
  · have hinf : phaseTypeSignDistance r = dist r 1 := by
      apply le_antisymm
      · exact Metric.infDist_le_dist_of_mem (by simp [phaseTypeSignSet])
      · unfold phaseTypeSignDistance
        rw [Metric.le_infDist phaseTypeSignSet_nonempty]
        intro y hy
        simp only [phaseTypeSignSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl
        · rw [Real.dist_eq, Real.dist_eq]
          have : |r - 1| ≤ |r - -1| := by
            rw [abs_of_nonneg (by linarith : 0 ≤ r - -1)]
            by_cases hrOne : r ≤ 1
            · rw [abs_of_nonpos (by linarith : r - 1 ≤ 0)]
              linarith
            · rw [abs_of_nonneg (by linarith : 0 ≤ r - 1)]
              linarith
          exact this
        · exact le_rfl
    rw [hinf, Real.dist_eq]
    simp [distanceToSign, roundSign, hr, abs_sub_comm]
  · have hrNeg : r < 0 := lt_of_not_ge hr
    have hinf : phaseTypeSignDistance r = dist r (-1) := by
      apply le_antisymm
      · exact Metric.infDist_le_dist_of_mem (by simp [phaseTypeSignSet])
      · unfold phaseTypeSignDistance
        rw [Metric.le_infDist phaseTypeSignSet_nonempty]
        intro y hy
        simp only [phaseTypeSignSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl
        · exact le_rfl
        · rw [Real.dist_eq, Real.dist_eq]
          have : |r - -1| ≤ |r - 1| := by
            rw [abs_of_nonpos (by linarith : r - 1 ≤ 0)]
            by_cases hrNegOne : r ≤ -1
            · rw [abs_of_nonpos (by linarith : r - -1 ≤ 0)]
              linarith
            · rw [abs_of_nonneg (by linarith : 0 ≤ r - -1)]
              linarith
          exact this
    rw [hinf, Real.dist_eq]
    simp [distanceToSign, roundSign, hr, abs_sub_comm]

/-- If `F` has derivative energy at most `4 * kappa` in every direction `t` with `v ⬝ t = 0`, then
`F` has mean squared distance at most `2 * kappa` from some affine Walsh function
`a + beta * (-1)^{v ⬝ x}`. -/
theorem exists_affineWalshModel_of_inactive
    {q : ℕ} (v : NonzeroVector q) (F : (Fin q → F2) → ℝ)
    (kappa : ℝ)
    (hinactive : ∀ t : DotKernel v.1,
      additiveDerivativeEnergy F t.1 ≤ 4 * kappa) :
    ∃ a beta : ℝ,
      Probability.avg (fun x ↦ (F x - affineWalshModel a beta v.1 x) ^ 2) ≤
        2 * kappa := by
  have hhalf := avg_sq_sub_twoHalfAverageApproximation_le_of_inactive
    v F kappa (by
      intro t
      simpa only [additiveDerivativeEnergy, additiveDerivative] using hinactive t)
  obtain ⟨a, beta, hmodel⟩ :=
    exists_affine_walsh_eq_twoHalfAverageApproximation v.1 F
  refine ⟨a, beta, ?_⟩
  convert hhalf using 1
  congr 1
  funext x
  rw [hmodel x]
  rfl

/-- Pinned affine Walsh model of an inactive function: if `F` has derivative energy at most
`4 * kappa` in every direction with `v ⬝ t = 0`, and its derivative in every direction with
`v ⬝ t = 1` has mean squared distance at most `110 * eta ^ 2` from `{-1, 1}`, then `F` has mean
squared distance at most `2 * kappa` from `a + beta * (-1)^{v ⬝ x}` with `a = E F` and
`|2 * |beta| - 1| ≤ √110 * eta + 2 * √(2 * kappa)`. -/
theorem exists_pinnedAffineWalshModel_of_inactive
    {q : ℕ} (v : NonzeroVector q) (F : (Fin q → F2) → ℝ)
    (kappa eta : ℝ) (heta : 0 ≤ eta)
    (hinactive : ∀ t : DotKernel v.1,
      additiveDerivativeEnergy F t.1 ≤ 4 * kappa)
    (hodd : ∀ t : Fin q → F2, dotProduct v.1 t = 1 →
      Probability.avg (fun x ↦ phaseTypeSignDistance (additiveDerivative t F x) ^ 2) ≤
        110 * eta ^ 2) :
    ∃ a beta : ℝ,
      Probability.avg (fun x ↦ (F x - affineWalshModel a beta v.1 x) ^ 2) ≤
          2 * kappa ∧
        a = Probability.avg F ∧
        |2 * |beta| - 1| ≤
          Real.sqrt 110 * eta + 2 * Real.sqrt (2 * kappa) := by
  have hhalf := avg_sq_sub_twoHalfAverageApproximation_le_of_inactive
    v F kappa (by
      intro t
      simpa only [additiveDerivativeEnergy, additiveDerivative] using hinactive t)
  obtain ⟨a, beta, hmodelExact⟩ :=
    exists_affine_walsh_eq_twoHalfAverageApproximation v.1 F
  have hmodelSq : Probability.avg (fun x ↦
      (F x - affineWalshModel a beta v.1 x) ^ 2) ≤ 2 * kappa := by
    convert hhalf using 1
    congr 1
    funext x
    rw [hmodelExact x]
    rfl
  have hoffset : a = Probability.avg F :=
    affineWalsh_offset_eq_avg_of_twoHalf v F a beta hmodelExact
  obtain ⟨i, hvi⟩ := exists_apply_eq_one_of_ne_zero v.2
  let t : Fin q → F2 := Pi.single i 1
  have ht : dotProduct v.1 t = 1 := by
    simp [t, dotProduct, Pi.single_apply, hvi]
  have hmodel : Real.sqrt (Probability.avg (fun x ↦
      (F x - affineWalshModel a beta v.1 x) ^ 2)) ≤
      Real.sqrt (2 * kappa) := Real.sqrt_le_sqrt hmodelSq
  have hsignSq : Probability.avg (fun x ↦
      distanceToSign (additiveDerivative t F x) ^ 2) ≤
      110 * eta ^ 2 := by
    rw [show (fun x ↦ distanceToSign (additiveDerivative t F x) ^ 2) =
        fun x ↦ phaseTypeSignDistance (additiveDerivative t F x) ^ 2 by
      funext x
      rw [phaseTypeSignDistance_eq_distanceToSign]]
    exact hodd t ht
  have hsign : Real.sqrt (Probability.avg (fun x ↦
      distanceToSign (additiveDerivative t F x) ^ 2)) ≤
      Real.sqrt 110 * eta := by
    calc
      Real.sqrt (Probability.avg (fun x ↦
          distanceToSign (additiveDerivative t F x) ^ 2)) ≤
          Real.sqrt (110 * eta ^ 2) := Real.sqrt_le_sqrt hsignSq
      _ = Real.sqrt 110 * eta := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 110)]
        rw [Real.sqrt_sq heta]
  have hgap := abs_two_mul_abs_beta_sub_one_le_of_odd_derivative
    F a beta (Real.sqrt 110 * eta) (Real.sqrt (2 * kappa)) v.1 t ht hmodel hsign
  exact ⟨a, beta, hmodelSq, hoffset, hgap⟩

end
end Grassmann.BilinearForms
