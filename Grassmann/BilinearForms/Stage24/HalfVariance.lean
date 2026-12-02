import Grassmann.BilinearForms.PhaseKernel.FiberProductUniformity
import Grassmann.BilinearForms.PhaseKernel.SubgroupVariance

/-!
# Half-variance identity

For a nonzero `v ∈ F₂^q`, translation by `x` identifies the hyperplane `v ⬝ t = 0` with the half
`v ⬝ z = v ⬝ x` containing `x`. The subgroup variance identity (Lemma 6.4 of "Dimension-Free
Stability of Boolean Degree One on Binary Bilinear Forms Graphs",
`avg_subgroup_sq_additiveDerivative`) therefore becomes the half-variance identity: the mean over
`t` in the hyperplane of `E (F(x + t) - F x)²` is twice the squared `L²` distance from `F` to its
conditional averages on the two halves, which form an affine Walsh function `f + β (-1)^{v ⬝ x}`.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- The hyperplane `{t | v ⬝ t = 0}` of `F₂^q`, as an additive subgroup. -/
abbrev DotKernel {q : ℕ} (v : Fin q → F2) :=
  (LinearMap.ker (dotFunctional v)).toAddSubgroup

/-- Translation by `x` identifies the dot-product kernel with the affine fiber containing
`x`. -/
def dotKernelCosetEquivDotFiber {q : ℕ} (v x : Fin q → F2) :
    DotKernel v ≃ DotFiber v (dotProduct v x) where
  toFun t := ⟨x + t.1, by
    change dotFunctional v (x + t.1) = dotFunctional v x
    rw [map_add, t.2, add_zero]⟩
  invFun z := ⟨z.1 + x, by
    change dotFunctional v (z.1 + x) = 0
    rw [map_add, show dotFunctional v z.1 = dotFunctional v x by exact z.2]
    exact f2_add_self _⟩
  left_inv t := by
    apply Subtype.ext
    funext i
    simp only [Pi.add_apply]
    rw [add_comm (x i) (t.1 i), add_assoc, f2_add_self, add_zero]
  right_inv z := by
    apply Subtype.ext
    funext i
    simp only [Pi.add_apply]
    rw [add_left_comm, f2_add_self, add_zero]

/-- Conditional average of a function on one binary dot-product fiber. -/
def dotFiberAverage {q : ℕ} (v : Fin q → F2) (F : (Fin q → F2) → ℝ)
    (b : F2) : ℝ :=
  Probability.avg (fun z : DotFiber v b ↦ F z.1)

/-- The average of `F` on the half `{z | v ⬝ z = v ⬝ x}` containing `x`. -/
def halfAverageApproximation {q : ℕ} (v : Fin q → F2)
    (F : (Fin q → F2) → ℝ) (x : Fin q → F2) : ℝ :=
  dotFiberAverage v F (dotProduct v x)

/-- Averaging on the coset `x + ker(⟨v,·⟩)` is exactly averaging on the affine
dot-product fiber containing `x`. -/
theorem subgroupAverage_dotKernel_eq_halfAverageApproximation {q : ℕ}
    (v : Fin q → F2) (F : (Fin q → F2) → ℝ) (x : Fin q → F2) :
    subgroupAverage (DotKernel v) F x = halfAverageApproximation v F x := by
  unfold subgroupAverage halfAverageApproximation dotFiberAverage
  exact Probability.avg_equiv (dotKernelCosetEquivDotFiber v x)
    (fun z : DotFiber v (dotProduct v x) ↦ F z.1)

/-- `halfAverageApproximation` written as a case split on `v ⬝ x = 0`. -/
def twoHalfAverageApproximation {q : ℕ} (v : Fin q → F2)
    (F : (Fin q → F2) → ℝ) (x : Fin q → F2) : ℝ :=
  if dotProduct v x = 0 then dotFiberAverage v F 0 else dotFiberAverage v F 1

/-- `halfAverageApproximation` agrees with its case-split form `twoHalfAverageApproximation`. -/
theorem halfAverageApproximation_eq_twoHalfAverageApproximation {q : ℕ}
    (v : Fin q → F2) (F : (Fin q → F2) → ℝ) (x : Fin q → F2) :
    halfAverageApproximation v F x = twoHalfAverageApproximation v F x := by
  rcases f2_eq_zero_or_one (dotProduct v x) with hzero | hone
  · simp [halfAverageApproximation, twoHalfAverageApproximation, hzero]
  · simp [halfAverageApproximation, twoHalfAverageApproximation, hone]

/-- The two-half conditional average is an affine Walsh function: there are `f`, `beta` with
`twoHalfAverageApproximation v F x = f + beta * (-1)^{v ⬝ x}` for all `x`. -/
theorem exists_affine_walsh_eq_twoHalfAverageApproximation {q : ℕ}
    (v : Fin q → F2) (F : (Fin q → F2) → ℝ) :
    ∃ f beta : ℝ, ∀ x : Fin q → F2,
      twoHalfAverageApproximation v F x =
        f + beta * Grassmann.f2Sign (dotProduct v x) := by
  let a0 := dotFiberAverage v F 0
  let a1 := dotFiberAverage v F 1
  refine ⟨(a0 + a1) / 2, (a0 - a1) / 2, ?_⟩
  intro x
  rcases f2_eq_zero_or_one (dotProduct v x) with hzero | hone
  · simp [twoHalfAverageApproximation, hzero, a0]
    ring
  · simp [twoHalfAverageApproximation, hone, a1]
    ring

/-- Half-variance identity: for nonzero `v`, the mean over the hyperplane `v ⬝ t = 0` of
`E (F(x + t) - F x)²` is twice the mean squared distance from `F` to its two-half conditional
average. -/
theorem avg_dotKernel_sq_derivative_eq_two_half_variance {q : ℕ}
    (v : NonzeroVector q) (F : (Fin q → F2) → ℝ) :
    Probability.avg (fun t : DotKernel v.1 ↦
        Probability.avg (fun x : Fin q → F2 ↦ (F (x + t.1) - F x) ^ 2)) =
      2 * Probability.avg (fun x : Fin q → F2 ↦
        (F x - twoHalfAverageApproximation v.1 F x) ^ 2) := by
  rw [avg_subgroup_sq_additiveDerivative]
  apply congrArg (fun value : ℝ ↦ 2 * value)
  apply Probability.avg_eq_of_const
  intro x
  rw [subgroupAverage_dotKernel_eq_halfAverageApproximation,
    halfAverageApproximation_eq_twoHalfAverageApproximation]

/-- If every derivative `E (F(x + t) - F x)²` with `v ⬝ t = 0` is at most `4 * kappa`, then `F` has
mean squared distance at most `2 * kappa` from its two-half conditional average. -/
theorem avg_sq_sub_twoHalfAverageApproximation_le_of_inactive {q : ℕ}
    (v : NonzeroVector q) (F : (Fin q → F2) → ℝ) (kappa : ℝ)
    (hinactive : ∀ t : DotKernel v.1,
      Probability.avg (fun x : Fin q → F2 ↦ (F (x + t.1) - F x) ^ 2) ≤ 4 * kappa) :
    Probability.avg (fun x : Fin q → F2 ↦
      (F x - twoHalfAverageApproximation v.1 F x) ^ 2) ≤ 2 * kappa := by
  have hderivative : Probability.avg (fun t : DotKernel v.1 ↦
      Probability.avg (fun x : Fin q → F2 ↦ (F (x + t.1) - F x) ^ 2)) ≤
      4 * kappa := by
    calc
      Probability.avg (fun t : DotKernel v.1 ↦
          Probability.avg (fun x : Fin q → F2 ↦ (F (x + t.1) - F x) ^ 2)) ≤
          Probability.avg (fun _t : DotKernel v.1 ↦ 4 * kappa) := by
        exact Probability.avg_le_avg hinactive
      _ = 4 * kappa := Probability.avg_const _
  rw [avg_dotKernel_sq_derivative_eq_two_half_variance] at hderivative
  linarith

end
end Grassmann.BilinearForms
