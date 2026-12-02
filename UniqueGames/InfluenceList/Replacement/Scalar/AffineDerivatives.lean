import UniqueGames.InfluenceList.Replacement.Scalar.Derivatives
import UniqueGames.InfluenceList.Replacement.Scalar.FirstTaylor

/-!
# Affine changes of scalar derivative bounds

The regularized Borell comparison function is obtained by composing Borell's `J` with affine
shrink maps of the coordinates. This file proves how uniform bounds on the first, second and
third derivatives of a one-variable function scale under multiplication by a constant `c`
(factor `|c|`) and under an affine reparametrization `t ↦ a + s t` (factor `|s|`, `s²`, `|s³|`).
These are used for the mixed partial bounds of the regularized function.
-/

namespace UniqueGames
section

noncomputable section

/--
Uniform first-derivative bounds are stable under multiplication by a scalar.
-/
theorem mooUniformFirstDerivBound_const_mul
    {φ : ℝ → ℝ} {M c : ℝ}
    (hφ : MooUniformFirstDerivBound φ M) :
    MooUniformFirstDerivBound (fun t : ℝ => c * φ t) (|c| * M) where
  contDiff := contDiff_const.mul hφ.contDiff
  bound := by
    intro t
    have hdiff : DifferentiableAt ℝ φ t :=
      (hφ.contDiff.differentiable (by norm_num)).differentiableAt
    have hderiv :
        deriv (fun u : ℝ => c * φ u) t = c * deriv φ t := by
      exact deriv_const_mul c hdiff
    calc
      |deriv (fun u : ℝ => c * φ u) t|
          = |c| * |deriv φ t| := by rw [hderiv, abs_mul]
      _ ≤ |c| * M :=
            mul_le_mul_of_nonneg_left (hφ.bound t) (abs_nonneg c)

/--
Uniform second-derivative bounds are stable under multiplication by a scalar.
-/
theorem mooUniformSecondDerivBound_const_mul
    {φ : ℝ → ℝ} {M c : ℝ}
    (hφ : MooUniformSecondDerivBound φ M) :
    MooUniformSecondDerivBound (fun t : ℝ => c * φ t) (|c| * M) where
  contDiff := contDiff_const.mul hφ.contDiff
  bound := by
    intro t
    have hcont : ContDiffAt ℝ 2 φ t := hφ.contDiff.contDiffAt
    have hiter :
        iteratedDeriv 2 (fun u : ℝ => c * φ u) t =
          c * iteratedDeriv 2 φ t := by
      exact iteratedDeriv_const_mul (𝕜 := ℝ) (n := 2)
        (f := φ) (x := t) c hcont
    calc
      |iteratedDeriv 2 (fun u : ℝ => c * φ u) t|
          = |c| * |iteratedDeriv 2 φ t| := by rw [hiter, abs_mul]
      _ ≤ |c| * M :=
            mul_le_mul_of_nonneg_left (hφ.bound t) (abs_nonneg c)

/--
Uniform third-derivative bounds are stable under multiplication by a scalar.
-/
theorem mooUniformThirdDerivBound_const_mul
    {φ : ℝ → ℝ} {M c : ℝ}
    (hφ : MooUniformThirdDerivBound φ M) :
    MooUniformThirdDerivBound (fun t : ℝ => c * φ t) (|c| * M) := by
  constructor
  · exact contDiff_const.mul hφ.1
  · intro t
    have hcont : ContDiffAt ℝ 3 φ t := hφ.1.contDiffAt
    have hiter :
        iteratedDeriv 3 (fun u : ℝ => c * φ u) t =
          c * iteratedDeriv 3 φ t := by
      exact iteratedDeriv_const_mul (𝕜 := ℝ) (n := 3)
        (f := φ) (x := t) c hcont
    calc
      |iteratedDeriv 3 (fun u : ℝ => c * φ u) t|
          = |c| * |iteratedDeriv 3 φ t| := by rw [hiter, abs_mul]
      _ ≤ |c| * M :=
            mul_le_mul_of_nonneg_left (hφ.2 t) (abs_nonneg c)

/--
Uniform first-derivative bounds scale by the absolute value of the affine
slope.
-/
theorem mooUniformFirstDerivBound_affine_comp
    {φ : ℝ → ℝ} {M a s : ℝ}
    (hφ : MooUniformFirstDerivBound φ M) :
    MooUniformFirstDerivBound (fun t : ℝ => φ (a + s * t)) (|s| * M) where
  contDiff := by
    exact hφ.contDiff.comp
      (contDiff_const.add (contDiff_const.mul contDiff_id))
  bound := by
    intro t
    have hderiv :
        deriv (fun u : ℝ => φ (a + s * u)) t =
          s * deriv φ (a + s * t) := by
      have hmul :=
        deriv_comp_mul_left s (fun u : ℝ => φ (a + u)) t
      have hshift :
          deriv (fun u : ℝ => φ (a + u)) (s * t) =
            deriv φ (a + s * t) := by
        simpa [mul_comm] using
          (deriv_comp_const_add (f := φ) (a := a) (x := s * t))
      rw [hmul, hshift]
      simp
    calc
      |deriv (fun u : ℝ => φ (a + s * u)) t|
          = |s| * |deriv φ (a + s * t)| := by
            rw [hderiv, abs_mul]
      _ ≤ |s| * M :=
            mul_le_mul_of_nonneg_left (hφ.bound (a + s * t)) (abs_nonneg s)

/--
Uniform second-derivative bounds scale by the square of the affine slope.
-/
theorem mooUniformSecondDerivBound_affine_comp
    {φ : ℝ → ℝ} {M a s : ℝ}
    (hφ : MooUniformSecondDerivBound φ M) :
    MooUniformSecondDerivBound (fun t : ℝ => φ (a + s * t)) (s ^ (2 : ℕ) * M) where
  contDiff := by
    exact hφ.contDiff.comp
      (contDiff_const.add (contDiff_const.mul contDiff_id))
  bound := by
    intro t
    have hshift_cont :
        ContDiff ℝ 2 (fun u : ℝ => φ (a + u)) := by
      exact hφ.contDiff.comp (contDiff_const.add contDiff_id)
    have hscale :=
      congrFun
        (iteratedDeriv_comp_const_mul
          (𝕜 := ℝ) (n := 2) (f := fun u : ℝ => φ (a + u))
          hshift_cont s) t
    have hshift :=
      congrFun
        (iteratedDeriv_comp_const_add
          (𝕜 := ℝ) (n := 2) (f := φ) a) (s * t)
    have hiter :
        iteratedDeriv 2 (fun u : ℝ => φ (a + s * u)) t =
          s ^ (2 : ℕ) * iteratedDeriv 2 φ (a + s * t) := by
      rw [hscale, hshift]
    have hs2 : 0 ≤ s ^ (2 : ℕ) := sq_nonneg s
    calc
      |iteratedDeriv 2 (fun u : ℝ => φ (a + s * u)) t|
          = s ^ (2 : ℕ) * |iteratedDeriv 2 φ (a + s * t)| := by
            rw [hiter, abs_mul, abs_of_nonneg hs2]
      _ ≤ s ^ (2 : ℕ) * M :=
            mul_le_mul_of_nonneg_left (hφ.bound (a + s * t)) hs2

/--
Uniform third-derivative bounds scale by the absolute cubic affine slope.
-/
theorem mooUniformThirdDerivBound_affine_comp
    {φ : ℝ → ℝ} {M a s : ℝ}
    (hφ : MooUniformThirdDerivBound φ M) :
    MooUniformThirdDerivBound
      (fun t : ℝ => φ (a + s * t)) (|s ^ (3 : ℕ)| * M) := by
  constructor
  · exact hφ.1.comp
      (contDiff_const.add (contDiff_const.mul contDiff_id))
  · intro t
    have hshift_cont :
        ContDiff ℝ 3 (fun u : ℝ => φ (a + u)) := by
      exact hφ.1.comp (contDiff_const.add contDiff_id)
    have hscale :=
      congrFun
        (iteratedDeriv_comp_const_mul
          (𝕜 := ℝ) (n := 3) (f := fun u : ℝ => φ (a + u))
          hshift_cont s) t
    have hshift :=
      congrFun
        (iteratedDeriv_comp_const_add
          (𝕜 := ℝ) (n := 3) (f := φ) a) (s * t)
    have hiter :
        iteratedDeriv 3 (fun u : ℝ => φ (a + s * u)) t =
          s ^ (3 : ℕ) * iteratedDeriv 3 φ (a + s * t) := by
      rw [hscale, hshift]
    calc
      |iteratedDeriv 3 (fun u : ℝ => φ (a + s * u)) t|
          = |s ^ (3 : ℕ)| * |iteratedDeriv 3 φ (a + s * t)| := by
            rw [hiter, abs_mul]
      _ ≤ |s ^ (3 : ℕ)| * M :=
            mul_le_mul_of_nonneg_left (hφ.2 (a + s * t)) (abs_nonneg _)

end

end
end UniqueGames
