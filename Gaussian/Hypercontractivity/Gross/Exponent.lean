import Gaussian.Hypercontractivity.SqrtTwo
import Gaussian.Measure.Basic
import Gaussian.OU.Basic

/-!
# The Gross–Nelson exponent curve and the regularized profile

The exponent curve `q(t) = 1 + e^{2t}`, which runs from `q(0) = 2` to `q(log √2) = 3`, and for a
nonnegative `f` and `ε > 0` the regularized orbit `u_ε(t) = P_t f + ε` of the
Ornstein–Uhlenbeck semigroup, its moment `A_ε(t) = E[u_ε(t)^{q(t)}]` and the log-normalized
profile `Φ_ε(t) = log A_ε(t) / q(t)`, so that `exp Φ_ε(t) = ‖u_ε(t)‖_{q(t)}`.
-/

namespace Gaussian

open _root_.MeasureTheory Gaussian

noncomputable section

/-- The Gross–Nelson exponent curve `q(t) = 1 + e^{2t}`. -/
def gaussianGrossQ (t : ℝ) : ℝ := 1 + Real.exp (2 * t)

lemma gaussianGrossQ_one_lt (t : ℝ) : 1 < gaussianGrossQ t := by
  have : 0 < Real.exp (2 * t) := Real.exp_pos _
  simpa [gaussianGrossQ] using (lt_add_of_pos_right 1 this)

lemma gaussianGrossQ_ne_zero (t : ℝ) : gaussianGrossQ t ≠ 0 := by
  exact ne_of_gt (lt_trans zero_lt_one (gaussianGrossQ_one_lt t))

lemma gaussianGrossQ_zero : gaussianGrossQ 0 = 2 := by
  norm_num [gaussianGrossQ]

lemma gaussianGrossQ_log_sqrt_two : gaussianGrossQ (Real.log (Real.sqrt 2)) = 3 := by
  have hsqrt2_pos : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  calc
    gaussianGrossQ (Real.log (Real.sqrt 2))
        = 1 + Real.exp (Real.log ((Real.sqrt 2) ^ (2 : ℕ))) := by
            rw [gaussianGrossQ]
            congr 1
            rw [← Real.log_rpow hsqrt2_pos]
            norm_num
    _ = 1 + 2 := by
          rw [Real.exp_log]
          · norm_num [Real.sq_sqrt (by positivity)]
          · positivity
    _ = 3 := by norm_num

/-- The Gross exponent curve is monotone: `q(t) = 1 + e^{2t}`.

With the right endpoint `T` of the Gross time interval left free, this gives `q t ≤ q T` on
`Set.Ioo 0 T`; the cap `q ≤ 3` is the case `T = log √2`. -/
lemma gaussianGrossQ_le_of_le {s t : ℝ} (hst : s ≤ t) :
    gaussianGrossQ s ≤ gaussianGrossQ t := by
  unfold gaussianGrossQ
  have : Real.exp (2 * s) ≤ Real.exp (2 * t) := Real.exp_le_exp.mpr (by linarith)
  linarith

lemma gaussianGrossQ_pos (t : ℝ) : 0 < gaussianGrossQ t :=
  lt_trans zero_lt_one (gaussianGrossQ_one_lt t)

/-- The regularized Ornstein–Uhlenbeck orbit `u_ε(t, x) = (P_t f)(x) + ε`. -/
def gaussianUε (n : ℕ) (f : (Fin n → ℝ) → ℝ) (ε : ℝ) (t : ℝ) (x : Fin n → ℝ) : ℝ :=
  ornsteinUhlenbeck' n t f x + ε

/-- The regularized moment `A_ε(t) = E[u_ε(t)^{q(t)}]` along the Ornstein–Uhlenbeck semigroup,
with `q = gaussianGrossQ`. -/
def gaussianAε (n : ℕ) (f : (Fin n → ℝ) → ℝ) (ε : ℝ) (t : ℝ) : ℝ :=
  Gaussian.gaussianMean n (fun x => (gaussianUε n f ε t x) ^ gaussianGrossQ t)

/-- The log-normalized profile `Φ_ε(t) = log A_ε(t) / q(t)`, the logarithm of the
`L^{q(t)}` norm of `u_ε(t)`. -/
def gaussianΦε (n : ℕ) (f : (Fin n → ℝ) → ℝ) (ε : ℝ) (t : ℝ) : ℝ :=
  Real.log (gaussianAε n f ε t) / gaussianGrossQ t

lemma gaussianUε_pos
    {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ε t : ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hε : 0 < ε) :
    ∀ x, 0 < gaussianUε n f ε t x := by
  intro x
  have hnonneg : 0 ≤ ornsteinUhlenbeck' n t f x :=
    ornsteinUhlenbeck'_nonneg hf_nonneg
  exact add_pos_of_nonneg_of_pos hnonneg hε

lemma integral_pos_of_forall_pos
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} (hpos : ∀ x, 0 < f x) (hfi : Integrable f μ) :
    0 < ∫ x, f x ∂μ := by
  have hsupp : Function.support f = Set.univ := by
    ext x
    simp [Function.mem_support, (hpos x).ne']
  have h_nonneg : ∀ x, 0 ≤ f x := fun x => le_of_lt (hpos x)
  have h_univ_pos : (0 : ENNReal) < μ Set.univ := by
    simp
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg h_nonneg hfi]
  simp [hsupp] at h_univ_pos ⊢

/-- `A_ε(t) > 0` for nonnegative `f` and `ε > 0`, provided `u_ε(t)^{q(t)}` is integrable. -/
lemma gaussianAε_pos
    {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ε t : ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hε : 0 < ε)
    (hAint : Integrable (fun x => (gaussianUε n f ε t x) ^ gaussianGrossQ t) (Gaussian.gaussianPi n)) :
    0 < gaussianAε n f ε t := by
  have hu_pos : ∀ x, 0 < gaussianUε n f ε t x := gaussianUε_pos hf_nonneg hε
  exact integral_pos_of_forall_pos
    (fun x => Real.rpow_pos_of_pos (hu_pos x) _) hAint

lemma exp_gaussianΦε_eq_gaussianAε_rpow
    {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ε t : ℝ}
    (hApos : 0 < gaussianAε n f ε t) :
    Real.exp (gaussianΦε n f ε t) = (gaussianAε n f ε t) ^ (1 / gaussianGrossQ t) := by
  rw [gaussianΦε]
  rw [show Real.log (gaussianAε n f ε t) / gaussianGrossQ t =
      Real.log (gaussianAε n f ε t) * (1 / gaussianGrossQ t) by
        field_simp [gaussianGrossQ_ne_zero t]]
  rw [Real.exp_mul, Real.exp_log hApos]

lemma gaussianAε_rpow_le_of_gaussianΦε_le
    {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ε s t : ℝ}
    (hApos_t : 0 < gaussianAε n f ε t)
    (hApos_s : 0 < gaussianAε n f ε s)
    (hΦ : gaussianΦε n f ε t ≤ gaussianΦε n f ε s) :
    (gaussianAε n f ε t) ^ (1 / gaussianGrossQ t) ≤
      (gaussianAε n f ε s) ^ (1 / gaussianGrossQ s) := by
  have hexp := Real.exp_le_exp.mpr hΦ
  rw [exp_gaussianΦε_eq_gaussianAε_rpow hApos_t,
    exp_gaussianΦε_eq_gaussianAε_rpow hApos_s] at hexp
  exact hexp

end

end Gaussian
