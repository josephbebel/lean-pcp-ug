import Gaussian.Hypercontractivity.Coordinate.SmoothTensorization
import Gaussian.Entropy.BoundedIntegrability
import Gaussian.Calculus.Gradient.Bridge

/-!
# Scaling the coordinate entropy and energy

This file shows that the Gaussian entropy and energy on `Fin n → ℝ` both scale linearly under
`g ↦ a g` for `a > 0`, and that smooth inputs are closed under `g ↦ a g + b` with
`a, b ≥ 0`, `a + b ≤ 1`. These turn the log-Sobolev inequality for `[0,1]`-valued smooth inputs
into the inequality for positive multiples of them (`mooGaussianCoordinateSmoothLogSobolev_scaled`).
-/

namespace Gaussian

open MeasureTheory Gaussian Gaussian

noncomputable section

lemma gradient'_const_mul_lambda
    {n : ℕ} (a : ℝ) (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (i : Fin n)
    (hg_diff : DifferentiableAt ℝ g x) :
    gradient' (fun y => a * g y) x i = a * gradient' g x i := by
  change gradient' (a • g) x i = a * gradient' g x i
  exact Gaussian.gradient'_const_smul a g x hg_diff i

lemma gradient'_mul_add_const
    {n : ℕ} (a b : ℝ) (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (i : Fin n)
    (hg_diff : DifferentiableAt ℝ g x) :
    gradient' (fun y => a * g y + b) x i = a * gradient' g x i := by
  have hsum :
      gradient' ((fun y => a * g y) + fun _ => b) x i =
        gradient' (fun y => a * g y) x i + gradient' (fun _ => b) x i := by
    exact Gaussian.gradient'_add (fun y => a * g y) (fun _ => b) x
      (hg_diff.const_mul a) (differentiableAt_const b) i
  change
    gradient' ((fun y => a * g y) + fun _ => b) x i =
      a * gradient' g x i
  rw [hsum, gradient'_const_mul_lambda a g x i hg_diff]
  simp

/-- Smooth inputs are closed under `g ↦ a g + b` for `a, b ≥ 0` with `a + b ≤ 1`. -/
theorem MooGaussianAεSmoothInput.affine
    {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg : MooGaussianAεSmoothInput n g)
    {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    MooGaussianAεSmoothInput n (fun x => a * g x + b) := by
  refine
    { range := ?_
      smooth := ?_
      grad_growth := ?_
      hess_growth := ?_
      third_growth := ?_ }
  · intro x
    constructor
    · nlinarith [(hg.range x).1]
    · nlinarith [(hg.range x).2]
  · simpa [smul_eq_mul] using (ContDiff.const_smul (c := a) hg.smooth).add contDiff_const
  · rcases hg.grad_growth with ⟨C, m, hC, hm, hbound⟩
    refine ⟨|a| * C + 1, m, by positivity, hm, ?_⟩
    intro i x
    have hg_diff : DifferentiableAt ℝ g x := by
      exact ((hg.smooth.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).differentiable
        (by norm_num : ((1 : ℕ∞) : WithTop ℕ∞) ≠ 0)).differentiableAt
    have hleft :
        gradient' (fun y => a * g y + b) x i = a * gradient' g x i := by
      exact gradient'_mul_add_const a b g x i hg_diff
    calc
      ‖gradient' (fun y => a * g y + b) x i‖ = ‖a * gradient' g x i‖ := by
          rw [hleft]
      _ = |a| * ‖gradient' g x i‖ := by rw [norm_mul, Real.norm_eq_abs]
      _ ≤ |a| * (C * (1 + ‖x‖ ^ m)) := by
          gcongr
          exact hbound i x
      _ ≤ (|a| * C + 1) * (1 + ‖x‖ ^ m) := by
          have hnonneg : 0 ≤ 1 + ‖x‖ ^ m := by positivity
          nlinarith
  · rcases hg.hess_growth with ⟨C, m, hC, hm, hbound⟩
    refine ⟨|a| * C + 1, m, by positivity, hm, ?_⟩
    intro i j x
    have hgi_diff : DifferentiableAt ℝ (fun z => gradient' g z i) x := by
      have hg_c2 : ContDiff ℝ 2 g := hg.smooth.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
      have hgi_c1 : ContDiff ℝ 1 (fun z => gradient' g z i) :=
        Gaussian.contDiff_one_gradient_component (n := n) (i := i) hg_c2
      exact (hgi_c1.differentiable (by norm_num)).differentiableAt
    have hleft :
        gradient' (gradient' (fun y => a * g y + b) · i) x j =
          a * gradient' (gradient' g · i) x j := by
      have hfun :
          (fun z => gradient' (fun y => a * g y + b) z i) =
            fun z => a * gradient' g z i := by
        funext z
        have hg_diff : DifferentiableAt ℝ g z := by
          exact ((hg.smooth.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).differentiable
            (by norm_num : ((1 : ℕ∞) : WithTop ℕ∞) ≠ 0)).differentiableAt
        exact gradient'_mul_add_const a b g z i hg_diff
      rw [hfun]
      exact gradient'_const_mul_lambda a (fun z => gradient' g z i) x j hgi_diff
    calc
      ‖gradient' (gradient' (fun y => a * g y + b) · i) x j‖ = ‖a * gradient' (gradient' g · i) x j‖ := by
          rw [hleft]
      _ = |a| * ‖gradient' (gradient' g · i) x j‖ := by rw [norm_mul, Real.norm_eq_abs]
      _ ≤ |a| * (C * (1 + ‖x‖ ^ m)) := by
          gcongr
          exact hbound i j x
      _ ≤ (|a| * C + 1) * (1 + ‖x‖ ^ m) := by
          have hnonneg : 0 ≤ 1 + ‖x‖ ^ m := by positivity
          nlinarith
  · rcases hg.third_growth with ⟨C, m, hC, hm, hbound⟩
    refine ⟨|a| * C + 1, m, by positivity, hm, ?_⟩
    intro i j k x
    have hgij_diff : DifferentiableAt ℝ (fun z => gradient' (gradient' g · i) z j) x := by
      have hg_c3 : ContDiff ℝ 3 g := hg.smooth
      have hgi_c2 : ContDiff ℝ 2 (fun z => gradient' g z i) :=
        Gaussian.contDiff_gradient_component (n := n) (i := i) hg_c3
      have hgij_c1 : ContDiff ℝ 1 (fun z => gradient' (gradient' g · i) z j) :=
        Gaussian.contDiff_one_gradient_component (n := n) (i := j) hgi_c2
      exact (hgij_c1.differentiable (by norm_num)).differentiableAt
    have hleft :
        gradient' (gradient' (gradient' (fun y => a * g y + b) · i) · j) x k =
          a * gradient' (gradient' (gradient' g · i) · j) x k := by
      have hfun :
          (fun z => gradient' (gradient' (fun y => a * g y + b) · i) z j) =
            fun z => a * gradient' (gradient' g · i) z j := by
        funext z
        have hgi_diff : DifferentiableAt ℝ (fun u => gradient' g u i) z := by
          have hg_c2 : ContDiff ℝ 2 g := hg.smooth.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
          have hgi_c1 : ContDiff ℝ 1 (fun u => gradient' g u i) :=
            Gaussian.contDiff_one_gradient_component (n := n) (i := i) hg_c2
          exact (hgi_c1.differentiable (by norm_num)).differentiableAt
        have hfun1 :
            (fun u => gradient' (fun y => a * g y + b) u i) =
              fun u => a * gradient' g u i := by
          funext u
          have hg_diff : DifferentiableAt ℝ g u := by
            exact ((hg.smooth.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).differentiable
              (by norm_num : ((1 : ℕ∞) : WithTop ℕ∞) ≠ 0)).differentiableAt
          exact gradient'_mul_add_const a b g u i hg_diff
        rw [hfun1]
        exact gradient'_const_mul_lambda a (fun u => gradient' g u i) z j hgi_diff
      rw [hfun]
      exact
        gradient'_const_mul_lambda a (fun z => gradient' (gradient' g · i) z j) x k
          hgij_diff
    calc
      ‖gradient'
          (gradient' (gradient' (fun y => a * g y + b) · i) · j) x k‖
          = ‖a * gradient' (gradient' (gradient' g · i) · j) x k‖ := by
          rw [hleft]
      _ = |a| * ‖gradient' (gradient' (gradient' g · i) · j) x k‖ := by
          rw [norm_mul, Real.norm_eq_abs]
      _ ≤ |a| * (C * (1 + ‖x‖ ^ m)) := by
          gcongr
          exact hbound i j k x
      _ ≤ (|a| * C + 1) * (1 + ‖x‖ ^ m) := by
          have hnonneg : 0 ≤ 1 + ‖x‖ ^ m := by positivity
          nlinarith

lemma gaussianEntropyCoord_const_mul_of_bounds
    {n : ℕ} {g : (Fin n → ℝ) → ℝ} {a c : ℝ}
    (ha : 0 < a)
    (hc : 0 < c)
    (hg_meas : Measurable g)
    (hlower : ∀ x, c ≤ g x)
    (hupper : ∀ x, g x ≤ 1) :
    gaussianEntropyCoord n (fun x => a * g x) = a * gaussianEntropyCoord n g := by
  let μ := Gaussian.coordinateGaussian n
  have hg_int : Integrable g μ := by
    refine integrable_of_bounded_prob (M := 1) hg_meas ?_
    intro x
    have hx0 : 0 ≤ g x := le_trans hc.le (hlower x)
    rw [Real.norm_eq_abs, abs_of_nonneg hx0]
    exact hupper x
  have hglog_int : Integrable (fun x => g x * Real.log (g x)) μ := by
    exact integrable_mul_log_of_bounds_prob hc (fun x => ⟨hlower x, hupper x⟩) hg_meas
  have hscaled_meas : Measurable (fun x => a * g x) := measurable_const.mul hg_meas
  have hscaled_lower : ∀ x, a * c ≤ a * g x := by
    intro x
    exact mul_le_mul_of_nonneg_left (hlower x) ha.le
  have hscaled_upper : ∀ x, a * g x ≤ a := by
    intro x
    simpa [one_mul] using mul_le_mul_of_nonneg_left (hupper x) ha.le
  have hscaled_int : Integrable (fun x => a * g x) μ := hg_int.const_mul a
  have hscaled_log_int :
      Integrable (fun x => (a * g x) * Real.log (a * g x)) μ := by
    have hsum_int :
        Integrable (fun x => a * (g x * Real.log (g x)) + (a * Real.log a) * g x) μ := by
      exact (hglog_int.const_mul a).add (hg_int.const_mul (a * Real.log a))
    refine hsum_int.congr ?_
    refine ae_of_all _ ?_
    intro x
    have hx_pos : 0 < g x := lt_of_lt_of_le hc (hlower x)
    change a * (g x * Real.log (g x)) + (a * Real.log a) * g x =
      (a * g x) * Real.log (a * g x)
    rw [Real.log_mul (ne_of_gt ha) (ne_of_gt hx_pos)]
    ring_nf
  rw [gaussianEntropyCoord, gaussianEntropyCoord]
  have hfirst :
      ∫ x, (a * g x) * Real.log (a * g x) ∂μ =
        a * ∫ x, g x * Real.log (g x) ∂μ +
          (a * Real.log a) * ∫ x, g x ∂μ := by
    calc
      ∫ x, (a * g x) * Real.log (a * g x) ∂μ
          = ∫ x, a * (g x * Real.log (g x)) + (a * Real.log a) * g x ∂μ := by
              refine integral_congr_ae ?_
              refine ae_of_all _ ?_
              intro x
              have hx_pos : 0 < g x := lt_of_lt_of_le hc (hlower x)
              simp only
              rw [Real.log_mul (ne_of_gt ha) (ne_of_gt hx_pos)]
              ring_nf
      _ = ∫ x, a * (g x * Real.log (g x)) ∂μ + ∫ x, (a * Real.log a) * g x ∂μ := by
            rw [integral_add (hglog_int.const_mul a) (hg_int.const_mul (a * Real.log a))]
      _ = a * ∫ x, g x * Real.log (g x) ∂μ + (a * Real.log a) * ∫ x, g x ∂μ := by
            rw [integral_const_mul, integral_const_mul]
  have hmean :
      ∫ x, a * g x ∂μ = a * ∫ x, g x ∂μ := by
    rw [integral_const_mul]
  rw [hfirst, hmean]
  set m : ℝ := ∫ x, g x ∂μ
  have hm_pos : 0 < m := by
    have hmono := integral_mono (integrable_const c) hg_int (fun x => hlower x)
    have hcint : ∫ x : Fin n → ℝ, c ∂μ = c := by simp [μ]
    rw [hcint] at hmono
    exact lt_of_lt_of_le hc hmono
  rw [Real.log_mul (ne_of_gt ha) (ne_of_gt hm_pos)]
  ring

lemma coordinateEnergy_const_mul
    {n : ℕ} {g : (Fin n → ℝ) → ℝ} {a : ℝ}
    (ha : 0 < a) :
    (∫ x, (1 / 2 : ℝ) *
        ((∑ i : Fin n, (gradient' (fun y => a * g y) x i) ^ (2 : ℕ)) / (a * g x))
        ∂Gaussian.coordinateGaussian n) =
      a * ∫ x, (1 / 2 : ℝ) *
        ((∑ i : Fin n, (gradient' g x i) ^ (2 : ℕ)) / g x)
        ∂Gaussian.coordinateGaussian n := by
  calc
    ∫ x, (1 / 2 : ℝ) *
        ((∑ i : Fin n, (gradient' (fun y => a * g y) x i) ^ (2 : ℕ)) / (a * g x))
        ∂Gaussian.coordinateGaussian n
      = ∫ x, a * ((1 / 2 : ℝ) *
          ((∑ i : Fin n, (gradient' g x i) ^ (2 : ℕ)) / g x))
          ∂Gaussian.coordinateGaussian n := by
            refine integral_congr_ae ?_
            refine ae_of_all _ ?_
            intro x
            by_cases hgx : g x = 0
            · simp [hgx]
            · have haneq : a ≠ 0 := ne_of_gt ha
              have hgrad_i :
                  ∀ i : Fin n, gradient' (fun y => a * g y) x i = a * gradient' g x i := by
                intro i
                change deriv (fun t => a * g (Function.update x i t)) (x i) =
                  a * deriv (fun t => g (Function.update x i t)) (x i)
                simp
              have hgrad :
                  (∑ i : Fin n, (gradient' (fun y => a * g y) x i) ^ (2 : ℕ)) =
                    a ^ (2 : ℕ) * ∑ i : Fin n, (gradient' g x i) ^ (2 : ℕ) := by
                calc
                  (∑ i : Fin n, (gradient' (fun y => a * g y) x i) ^ (2 : ℕ))
                      = ∑ i : Fin n, (a * gradient' g x i) ^ (2 : ℕ) := by
                          refine Finset.sum_congr rfl ?_
                          intro i _
                          rw [hgrad_i i]
                  _ = a ^ (2 : ℕ) * ∑ i : Fin n, (gradient' g x i) ^ (2 : ℕ) := by
                        simp [pow_two, Finset.mul_sum]
                        ring_nf
              show (1 / 2 : ℝ) * ((∑ i : Fin n, gradient' (fun y => a * g y) x i ^ (2 : ℕ)) / (a * g x)) =
                  a * ((1 / 2 : ℝ) * ((∑ i : Fin n, gradient' g x i ^ (2 : ℕ)) / g x))
              rw [hgrad]
              field_simp [hgx, haneq]
    _ = a * ∫ x, (1 / 2 : ℝ) *
          ((∑ i : Fin n, (gradient' g x i) ^ (2 : ℕ)) / g x)
          ∂Gaussian.coordinateGaussian n := by
            rw [integral_const_mul]

/-- The log-Sobolev inequality `Ent(a g) ≤ ½ ∫ |∇(a g)|²/(a g) dγ` for `a > 0` and a smooth input
`g` bounded below by a constant `c > 0`. -/
theorem mooGaussianCoordinateSmoothLogSobolev_scaled
    {n : ℕ} {g : (Fin n → ℝ) → ℝ} {a c : ℝ}
    (hg : MooGaussianAεSmoothInput n g)
    (ha : 0 < a)
    (hc : 0 < c)
    (hlower : ∀ x, c ≤ g x) :
    gaussianEntropyCoord n (fun x => a * g x) ≤
      ∫ x, (1 / 2 : ℝ) *
        ((∑ i : Fin n, (gradient' (fun y => a * g y) x i) ^ (2 : ℕ)) / (a * g x))
        ∂Gaussian.coordinateGaussian n := by
  have hbase :=
    mooGaussianCoordinateSmoothLogSobolevAt_all n g hg hc hlower
  rw [gaussianEntropyCoord_const_mul_of_bounds
      (ha := ha) (hc := hc) (hg_meas := hg.smooth.continuous.measurable)
      (hlower := hlower) (hupper := fun x => (hg.range x).2)]
  rw [coordinateEnergy_const_mul (a := a) (g := g) ha]
  exact mul_le_mul_of_nonneg_left hbase ha.le

end

end Gaussian
