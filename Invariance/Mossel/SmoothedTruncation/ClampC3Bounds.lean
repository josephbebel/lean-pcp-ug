import Invariance.Mossel.SmoothedTruncation.Clamp
import Invariance.Mossel.CJ.Product.TaylorRemainder
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# `C^3` derivative bounds for the smooth clamp

The smooth clamp `transitionSmoothClamp` of `Invariance.Mossel.SmoothedTruncation.Clamp` is used
for the `χ = truncProd` half of Theorem 4.2 of Mossel, *Gaussian bounds for noise correlation of
functions*. This file proves that for each `λ > 0` its first three derivatives are bounded on
`ℝ` (`ScalarProductC3Bounds`), as required by the product form of the invariance estimate
(Theorem 4.1, called CJ in Lean names). The bounds are non-explicit: they come from compactness
of `[0,1]` and the fact that the clamp is constant off `[0,1]`.
-/

namespace Invariance.Mossel

open scoped BigOperators


noncomputable section

theorem transitionSmoothClamp_eq_zero_on_Iio
    {lam : ℝ} (hlam : 0 < lam) :
    Set.EqOn (transitionSmoothClamp lam) (fun _ : ℝ => 0) (Set.Iio 0) := by
  intro x hx
  unfold transitionSmoothClamp
  exact transitionSmoothClampCore_of_nonpos
    (smoothClampWidth_pos hlam) (smoothClampWidth_le_half lam) hx.le

theorem transitionSmoothClamp_eq_one_on_Ioi
    {lam : ℝ} (hlam : 0 < lam) :
    Set.EqOn (transitionSmoothClamp lam) (fun _ : ℝ => 1) (Set.Ioi 1) := by
  intro x hx
  unfold transitionSmoothClamp
  exact transitionSmoothClampCore_of_one_le (smoothClampWidth_pos hlam) hx.le

theorem iteratedDeriv_transitionSmoothClamp_of_lt_zero
    {lam x : ℝ} (hlam : 0 < lam) (r : ℕ) (hx : x < 0) :
    iteratedDeriv r (transitionSmoothClamp lam) x = 0 := by
  have hEqOn := transitionSmoothClamp_eq_zero_on_Iio (lam := lam) hlam
  have h :=
    Set.EqOn.iteratedDeriv_of_isOpen
      (f := transitionSmoothClamp lam) (g := fun _ : ℝ => 0)
      hEqOn isOpen_Iio r hx
  rw [h]
  simp

theorem iteratedDeriv_transitionSmoothClamp_of_one_lt
    {lam x : ℝ} (hlam : 0 < lam) (r : ℕ) (hx : 1 < x) :
    iteratedDeriv (r + 1) (transitionSmoothClamp lam) x = 0 := by
  have hEqOn := transitionSmoothClamp_eq_one_on_Ioi (lam := lam) hlam
  have h :=
    Set.EqOn.iteratedDeriv_of_isOpen
      (f := transitionSmoothClamp lam) (g := fun _ : ℝ => 1)
      hEqOn isOpen_Ioi (r + 1) hx
  rw [h]
  rw [iteratedDeriv_const]
  simp

theorem exists_abs_iteratedDeriv_transitionSmoothClamp_le
    {lam : ℝ} (hlam : 0 < lam) (r : ℕ) (hr : 1 ≤ r) (hr3 : r ≤ 3) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ x : ℝ, |iteratedDeriv r (transitionSmoothClamp lam) x| ≤ D := by
  let ψ : ℝ → ℝ := transitionSmoothClamp lam
  have hψ : ContDiff ℝ 3 ψ := contDiff_transitionSmoothClamp lam
  have hcont : Continuous (iteratedDeriv r ψ) :=
    hψ.continuous_iteratedDeriv r (by exact_mod_cast hr3)
  rcases isCompact_Icc.exists_bound_of_continuousOn
      (hcont.continuousOn (s := Set.Icc (0 : ℝ) 1)) with
    ⟨C, hC⟩
  refine ⟨max C 0, le_max_right C 0, ?_⟩
  intro x
  by_cases hxI : x ∈ Set.Icc (0 : ℝ) 1
  · have hCx : |iteratedDeriv r ψ x| ≤ C := by
      simpa [Real.norm_eq_abs, ψ] using hC x hxI
    exact hCx.trans (le_max_left C 0)
  · have hxlt_or : x < 0 ∨ 1 < x := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hxI
      exact hxI
    rcases hxlt_or with hxlt | hxgt
    · rw [iteratedDeriv_transitionSmoothClamp_of_lt_zero hlam r hxlt]
      simp [le_max_right C 0]
    · rcases Nat.exists_eq_succ_of_ne_zero (ne_of_gt hr) with ⟨s, rfl⟩
      rw [iteratedDeriv_transitionSmoothClamp_of_one_lt hlam s hxgt]
      simp [le_max_right C 0]

/--
For `λ > 0`, the smooth clamp has finite global bounds on its first, second and third
derivatives, so it satisfies `ScalarProductC3Bounds`.

The constants are existential. Explicit `O(1)`, `O(λ^{-1})` and `O(λ^{-2})` bounds, as in the
paper, are proved in `Invariance.Mossel.SmoothedTruncation.ClampDerivativeGrowth`.
-/
theorem exists_scalarProductC3Bounds_transitionSmoothClamp
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ D₁ D₂ D₃ : ℝ,
      ScalarProductC3Bounds (transitionSmoothClamp lam) D₁ D₂ D₃ := by
  rcases exists_abs_iteratedDeriv_transitionSmoothClamp_le
      (lam := lam) hlam 1 (by norm_num) (by norm_num) with
    ⟨D₁, hD₁0, hD₁⟩
  rcases exists_abs_iteratedDeriv_transitionSmoothClamp_le
      (lam := lam) hlam 2 (by norm_num) (by norm_num) with
    ⟨D₂, hD₂0, hD₂⟩
  rcases exists_abs_iteratedDeriv_transitionSmoothClamp_le
      (lam := lam) hlam 3 (by norm_num) (by norm_num) with
    ⟨D₃, hD₃0, hD₃⟩
  refine ⟨D₁, D₂, D₃, ?_⟩
  refine
    { contDiff := contDiff_transitionSmoothClamp lam
      value_le_one := ?_
      deriv_le := ?_
      deriv2_le := hD₂
      deriv3_le := hD₃
      deriv_nonneg := hD₁0
      deriv2_nonneg := hD₂0
      deriv3_nonneg := hD₃0 }
  · intro x
    have hrange := transitionSmoothClamp_range hlam x
    rw [abs_of_nonneg hrange.1]
    exact hrange.2
  · intro x
    simpa [iteratedDeriv_one] using hD₁ x

end

end Invariance.Mossel
