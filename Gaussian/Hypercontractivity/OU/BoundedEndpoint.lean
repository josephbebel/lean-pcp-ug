import Gaussian.Hypercontractivity.OU.BoundedReduction
import Gaussian.Hypercontractivity.OU.Positivity
import Gaussian.Measure.Range01.Endpoint
import Gaussian.Measure.Range01.Shift
import Gaussian.OU.ConstMul
import Gaussian.OU.Positivity

/-!
# The bounded `L² → L³` estimate without regularization

Assuming the square form `Ent(v²) ≤ 2 ∫ |∇v|²` of the Euclidean Gaussian log-Sobolev inequality
(`GaussianEuclideanLogSobolevSq`), this file removes the `ε`-regularization from the Gaussian
`L² → L³` estimate at `ρ = 1/√2`: first for measurable `f` with values in `[0,1]`, then by scaling
for nonnegative bounded `f`, and finally, via `|U_ρ f| ≤ U_ρ |f|`, for every bounded measurable
`f`: `E[|U_{1/√2} f|³] ≤ E[f²]^{3/2}`.

`GaussianEuclideanLogSobolevSq` assumes no integrability and, with Bochner integrals, is false as
stated (see its docstring), so these results are conditional reductions. The unconditional
bounded estimate is `mooGaussianOUHypercontractiveSqrtTwo_of_bdd_exists_theorem`.
-/

namespace Gaussian

open MeasureTheory Gaussian Gaussian

noncomputable section

/-- Assuming `GaussianEuclideanLogSobolevSq`, `E[(U_{1/√2} f)³] ≤ E[f²]^{3/2}` for every
measurable `f` with values in `[0,1]`. -/
theorem mooGaussianOUHypercontractiveSqrtTwoNonneg_range01_of_euclideanLogSobolevSq
    (hls : GaussianEuclideanLogSobolevSq)
    {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ z, 0 ≤ f z ∧ f z ≤ 1) :
    Gaussian.gaussianMean n (fun z => (gaussianNoiseOp n (1 / Real.sqrt 2) f z) ^ (3 : ℕ)) ≤
      (Gaussian.gaussianMean n (fun z => (f z) ^ (2 : ℕ))) ^ (3 / 2 : ℝ) := by
  let g : (Fin n → ℝ) → ℝ := ornsteinUhlenbeck' n (Real.log (Real.sqrt 2)) f
  have hg_meas : Measurable g := by
    have hmeas : Measurable (gaussianNoiseOp n (1 / Real.sqrt 2 : ℝ) f) :=
      (stronglyMeasurable_gaussianNoiseOp n (1 / Real.sqrt 2 : ℝ) f hf_meas).measurable
    have hEq :
        gaussianNoiseOp n (1 / Real.sqrt 2 : ℝ) f =
          ornsteinUhlenbeck' n (Real.log (Real.sqrt 2)) f := by
      funext x
      simp [ornsteinUhlenbeck', exp_neg_log_sqrt_two]
    rw [hEq] at hmeas
    simpa [g] using hmeas
  have hg_range : ∀ z, 0 ≤ g z ∧ g z ≤ 1 := by
    intro z
    simpa [g, ornsteinUhlenbeck', exp_neg_log_sqrt_two] using
      ornsteinUhlenbeck'_range_01 f hf_range (Real.log (Real.sqrt 2)) z
  let lhs : ℝ → ℝ := fun ε =>
    (Gaussian.gaussianMean n (fun z => (g z + ε) ^ (3 : ℕ))) ^ (1 / 3 : ℝ)
  let rhs : ℝ → ℝ := fun ε =>
    (Gaussian.gaussianMean n (fun z => (f z + ε) ^ (2 : ℕ))) ^ (1 / 2 : ℝ)
  have hlhs :
      Filter.Tendsto lhs (nhdsWithin 0 (Set.Ioi 0)) (nhds (lhs 0)) := by
    have hMom :=
      tendsto_gaussianMean_shift_cube_at_zero_of_range01 hg_meas hg_range
    have : Filter.Tendsto (fun ε => (Gaussian.gaussianMean n (fun z => (g z + ε) ^ (3 : ℕ))) ^ (1 / 3 : ℝ))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((Gaussian.gaussianMean n (fun z => g z ^ (3 : ℕ))) ^ (1 / 3 : ℝ))) := by
      exact (Real.continuousAt_rpow_const _ _ (Or.inr (by positivity))).tendsto.comp hMom
    simpa [lhs] using this
  have hrhs :
      Filter.Tendsto rhs (nhdsWithin 0 (Set.Ioi 0)) (nhds (rhs 0)) := by
    have hMom :=
      tendsto_gaussianMean_shift_sq_at_zero_of_range01 hf_meas hf_range
    have : Filter.Tendsto (fun ε => (Gaussian.gaussianMean n (fun z => (f z + ε) ^ (2 : ℕ))) ^ (1 / 2 : ℝ))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((Gaussian.gaussianMean n (fun z => f z ^ (2 : ℕ))) ^ (1 / 2 : ℝ))) := by
      exact (Real.continuousAt_rpow_const _ _ (Or.inr (by positivity))).tendsto.comp hMom
    simpa [rhs] using this
  have hineq :
      ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), lhs ε ≤ rhs ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simpa [lhs, rhs, g, ornsteinUhlenbeck', exp_neg_log_sqrt_two] using
      mooGaussianOUHypercontractiveSqrtTwoNonnegEps_of_euclideanLogSobolevSq_of_range01
        hls f ε hf_meas hf_range (by simpa using hε)
  have hlim := le_of_tendsto_of_tendsto hlhs hrhs hineq
  have hroot :
      (Gaussian.gaussianMean n (fun z => (gaussianNoiseOp n (1 / Real.sqrt 2) f z) ^ (3 : ℕ))) ^ (1 / 3 : ℝ) ≤
        (Gaussian.gaussianMean n (fun z => (f z) ^ (2 : ℕ))) ^ (1 / 2 : ℝ) := by
    simpa [lhs, rhs, g, ornsteinUhlenbeck', exp_neg_log_sqrt_two] using hlim
  have hA0 :
      0 ≤ Gaussian.gaussianMean n (fun z => (gaussianNoiseOp n (1 / Real.sqrt 2) f z) ^ (3 : ℕ)) := by
    refine integral_nonneg ?_
    intro z
    have hz := ornsteinUhlenbeck'_range_01 f hf_range (Real.log (Real.sqrt 2)) z
    simpa [ornsteinUhlenbeck', exp_neg_log_sqrt_two] using pow_nonneg hz.1 3
  have hnonneg :
      0 ≤
        (Gaussian.gaussianMean n (fun z => (gaussianNoiseOp n (1 / Real.sqrt 2) f z) ^ (3 : ℕ))) ^
          (1 / 3 : ℝ) := by
    exact Real.rpow_nonneg hA0 _
  calc
    Gaussian.gaussianMean n (fun z => (gaussianNoiseOp n (1 / Real.sqrt 2) f z) ^ (3 : ℕ))
        = ((Gaussian.gaussianMean n (fun z => (gaussianNoiseOp n (1 / Real.sqrt 2) f z) ^ (3 : ℕ))) ^
            (1 / 3 : ℝ)) ^ (3 : ℕ) := by
            have hA :
                ((Gaussian.gaussianMean n (fun z => (gaussianNoiseOp n (1 / Real.sqrt 2) f z) ^ (3 : ℕ))) ^
                    (1 / 3 : ℝ)) ^ (3 : ℕ) =
                  Gaussian.gaussianMean n (fun z => (gaussianNoiseOp n (1 / Real.sqrt 2) f z) ^ (3 : ℕ)) := by
              simpa [one_div] using
                (Real.rpow_inv_natCast_pow hA0 (show (3 : ℕ) ≠ 0 by norm_num))
            exact hA.symm
    _ ≤ ((Gaussian.gaussianMean n (fun z => (f z) ^ (2 : ℕ))) ^ (1 / 2 : ℝ)) ^ (3 : ℕ) := by
          exact pow_le_pow_left₀ hnonneg hroot 3
    _ = (Gaussian.gaussianMean n (fun z => (f z) ^ (2 : ℕ))) ^ (3 / 2 : ℝ) := by
          have hB0 : 0 ≤ Gaussian.gaussianMean n (fun z => (f z) ^ (2 : ℕ)) := by
            refine integral_nonneg ?_
            intro z
            exact pow_nonneg (hf_range z).1 2
          rw [← Real.rpow_natCast, ← Real.rpow_mul]
          · norm_num
          · exact hB0

/-- The root form `E[(U_{1/√2} f)³]^{1/3} ≤ E[f²]^{1/2}` of
`mooGaussianOUHypercontractiveSqrtTwoNonneg_range01_of_euclideanLogSobolevSq`. -/
theorem mooGaussianOUHypercontractiveSqrtTwoNonneg_range01_root_of_euclideanLogSobolevSq
    (hls : GaussianEuclideanLogSobolevSq)
    {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ z, 0 ≤ f z ∧ f z ≤ 1) :
    (Gaussian.gaussianMean n (fun z => (gaussianNoiseOp n (1 / Real.sqrt 2) f z) ^ (3 : ℕ))) ^ (1 / 3 : ℝ) ≤
      (Gaussian.gaussianMean n (fun z => (f z) ^ (2 : ℕ))) ^ (1 / 2 : ℝ) := by
  have hmain :=
    mooGaussianOUHypercontractiveSqrtTwoNonneg_range01_of_euclideanLogSobolevSq
      hls f hf_meas hf_range
  have hnonneg :
      0 ≤ Gaussian.gaussianMean n (fun z => (gaussianNoiseOp n (1 / Real.sqrt 2) f z) ^ (3 : ℕ)) := by
    refine integral_nonneg ?_
    intro z
    have hz := ornsteinUhlenbeck'_range_01 f hf_range (Real.log (Real.sqrt 2)) z
    simpa [ornsteinUhlenbeck', exp_neg_log_sqrt_two] using pow_nonneg hz.1 3
  calc
    (Gaussian.gaussianMean n (fun z => (gaussianNoiseOp n (1 / Real.sqrt 2) f z) ^ (3 : ℕ))) ^ (1 / 3 : ℝ)
        ≤ ((Gaussian.gaussianMean n (fun z => (f z) ^ (2 : ℕ))) ^ (3 / 2 : ℝ)) ^ (1 / 3 : ℝ) := by
            exact Real.rpow_le_rpow hnonneg hmain (by positivity)
    _ = (Gaussian.gaussianMean n (fun z => (f z) ^ (2 : ℕ))) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_mul]
          norm_num
          exact integral_nonneg (fun z => by positivity)

/-- Assuming `GaussianEuclideanLogSobolevSq`, `E[(U_{1/√2} f)³]^{1/3} ≤ E[f²]^{1/2}` for every
measurable `f` with `0 ≤ f ≤ M`, by rescaling to `[0,1]`. -/
theorem mooGaussianOUHypercontractiveSqrtTwoNonneg_bdd_root_of_euclideanLogSobolevSq
    (hls : GaussianEuclideanLogSobolevSq)
    {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_nonneg : ∀ z, 0 ≤ f z)
    {M : ℝ} (hM_pos : 0 < M)
    (hM : ∀ z, f z ≤ M) :
    (Gaussian.gaussianMean n (fun z => (gaussianNoiseOp n (1 / Real.sqrt 2) f z) ^ (3 : ℕ))) ^ (1 / 3 : ℝ) ≤
      (Gaussian.gaussianMean n (fun z => (f z) ^ (2 : ℕ))) ^ (1 / 2 : ℝ) := by
  let c : ℝ := M⁻¹
  let g : (Fin n → ℝ) → ℝ := fun z => c * f z
  have hc_pos : 0 < c := by
    dsimp [c]
    exact inv_pos.mpr hM_pos
  have hc_nonneg : 0 ≤ c := hc_pos.le
  have hg_meas : Measurable g := measurable_const.mul hf_meas
  have hg_range : ∀ z, 0 ≤ g z ∧ g z ≤ 1 := by
    intro z
    constructor
    · exact mul_nonneg hc_nonneg (hf_nonneg z)
    · dsimp [g, c]
      have hz : f z * M⁻¹ ≤ M * M⁻¹ := by
        exact mul_le_mul_of_nonneg_right (hM z) hc_nonneg
      simpa [hM_pos.ne', mul_comm, mul_left_comm, mul_assoc] using hz
  have hscaled :=
    mooGaussianOUHypercontractiveSqrtTwoNonneg_range01_root_of_euclideanLogSobolevSq
      hls g hg_meas hg_range
  have hleft :
      (Gaussian.gaussianMean n (fun z => (gaussianNoiseOp n (1 / Real.sqrt 2) g z) ^ (3 : ℕ))) ^ (1 / 3 : ℝ) =
        c * (Gaussian.gaussianMean n (fun z => (gaussianNoiseOp n (1 / Real.sqrt 2) f z) ^ (3 : ℕ))) ^ (1 / 3 : ℝ) := by
    rw [gaussianNoiseOp_const_mul, gaussianMean_cube_const_mul]
    have hA0 :
        0 ≤ Gaussian.gaussianMean n (fun z => (gaussianNoiseOp n (1 / Real.sqrt 2) f z) ^ (3 : ℕ)) := by
      refine integral_nonneg ?_
      intro z
      simpa [ornsteinUhlenbeck', exp_neg_log_sqrt_two] using
        pow_nonneg (ornsteinUhlenbeck'_nonneg (n := n) (t := Real.log (Real.sqrt 2))
          (f := f) (x := z) hf_nonneg) 3
    rw [Real.mul_rpow (pow_nonneg hc_nonneg _) hA0]
    rw [show (c ^ (3 : ℕ)) ^ (1 / 3 : ℝ) = c by
      simpa [one_div] using
        (Real.pow_rpow_inv_natCast hc_nonneg (show (3 : ℕ) ≠ 0 by norm_num))]
  have hright :
      (Gaussian.gaussianMean n (fun z => (g z) ^ (2 : ℕ))) ^ (1 / 2 : ℝ) =
        c * (Gaussian.gaussianMean n (fun z => (f z) ^ (2 : ℕ))) ^ (1 / 2 : ℝ) := by
    rw [gaussianMean_sq_const_mul]
    have hA0 :
        0 ≤ Gaussian.gaussianMean n (fun z => (f z) ^ (2 : ℕ)) := by
      refine integral_nonneg ?_
      intro z
      exact pow_nonneg (hf_nonneg z) 2
    rw [Real.mul_rpow (pow_nonneg hc_nonneg _) hA0]
    rw [show (c ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = c by
      simpa [one_div] using
        (Real.pow_rpow_inv_natCast hc_nonneg (show (2 : ℕ) ≠ 0 by norm_num))]
  rw [hleft, hright] at hscaled
  exact le_of_mul_le_mul_left hscaled hc_pos

/-- Assuming `GaussianEuclideanLogSobolevSq`, `E[(U_{1/√2} f)³] ≤ E[f²]^{3/2}` for every
measurable `f` with `0 ≤ f ≤ M`. -/
theorem mooGaussianOUHypercontractiveSqrtTwoNonneg_bdd_of_euclideanLogSobolevSq
    (hls : GaussianEuclideanLogSobolevSq)
    {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_nonneg : ∀ z, 0 ≤ f z)
    {M : ℝ} (hM_pos : 0 < M)
    (hM : ∀ z, f z ≤ M) :
    Gaussian.gaussianMean n (fun z => (gaussianNoiseOp n (1 / Real.sqrt 2) f z) ^ (3 : ℕ)) ≤
      (Gaussian.gaussianMean n (fun z => (f z) ^ (2 : ℕ))) ^ (3 / 2 : ℝ) := by
  have hroot :=
    mooGaussianOUHypercontractiveSqrtTwoNonneg_bdd_root_of_euclideanLogSobolevSq
      hls f hf_meas hf_nonneg hM_pos hM
  have hnonneg :
      0 ≤ (Gaussian.gaussianMean n (fun z => (gaussianNoiseOp n (1 / Real.sqrt 2) f z) ^ (3 : ℕ))) ^ (1 / 3 : ℝ) := by
    have hA0 :
        0 ≤ Gaussian.gaussianMean n (fun z => (gaussianNoiseOp n (1 / Real.sqrt 2) f z) ^ (3 : ℕ)) := by
      refine integral_nonneg ?_
      intro z
      simpa [ornsteinUhlenbeck', exp_neg_log_sqrt_two] using
        pow_nonneg (ornsteinUhlenbeck'_nonneg (n := n) (t := Real.log (Real.sqrt 2))
          (f := f) (x := z) hf_nonneg) 3
    exact Real.rpow_nonneg hA0 _
  calc
    Gaussian.gaussianMean n (fun z => (gaussianNoiseOp n (1 / Real.sqrt 2) f z) ^ (3 : ℕ))
        = ((Gaussian.gaussianMean n (fun z => (gaussianNoiseOp n (1 / Real.sqrt 2) f z) ^ (3 : ℕ))) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) := by
            have hA0 :
                0 ≤ Gaussian.gaussianMean n (fun z => (gaussianNoiseOp n (1 / Real.sqrt 2) f z) ^ (3 : ℕ)) := by
              refine integral_nonneg ?_
              intro z
              simpa [ornsteinUhlenbeck', exp_neg_log_sqrt_two] using
                pow_nonneg (ornsteinUhlenbeck'_nonneg (n := n) (t := Real.log (Real.sqrt 2))
                  (f := f) (x := z) hf_nonneg) 3
            have hA :
                ((Gaussian.gaussianMean n (fun z => (gaussianNoiseOp n (1 / Real.sqrt 2) f z) ^ (3 : ℕ))) ^
                    (1 / 3 : ℝ)) ^ (3 : ℕ) =
                  Gaussian.gaussianMean n (fun z => (gaussianNoiseOp n (1 / Real.sqrt 2) f z) ^ (3 : ℕ)) := by
              simpa [one_div] using
                (Real.rpow_inv_natCast_pow hA0 (show (3 : ℕ) ≠ 0 by norm_num))
            exact hA.symm
    _ ≤ ((Gaussian.gaussianMean n (fun z => (f z) ^ (2 : ℕ))) ^ (1 / 2 : ℝ)) ^ (3 : ℕ) := by
          exact pow_le_pow_left₀ hnonneg hroot 3
    _ = (Gaussian.gaussianMean n (fun z => (f z) ^ (2 : ℕ))) ^ (3 / 2 : ℝ) := by
          have hB0 : 0 ≤ Gaussian.gaussianMean n (fun z => (f z) ^ (2 : ℕ)) := by
            refine integral_nonneg ?_
            intro z
            exact pow_nonneg (hf_nonneg z) 2
          rw [← Real.rpow_natCast, ← Real.rpow_mul]
          norm_num
          exact hB0

/-- Assuming `GaussianEuclideanLogSobolevSq`, `E[|U_{1/√2} f|³] ≤ E[f²]^{3/2}` for every
measurable `f` with `|f| ≤ M`, `M > 0`. -/
theorem mooGaussianOUHypercontractiveSqrtTwo_of_euclideanLogSobolevSq_of_bdd
    (hls : GaussianEuclideanLogSobolevSq)
    {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    {M : ℝ} (hM_pos : 0 < M)
    (hM : ∀ z, |f z| ≤ M) :
    Gaussian.gaussianMean n (fun z => |gaussianNoiseOp n (1 / Real.sqrt 2) f z| ^ (3 : ℕ)) ≤
      (Gaussian.gaussianMean n (fun z => (f z) ^ (2 : ℕ))) ^ (3 / 2 : ℝ) := by
  have habs_meas : Measurable (fun z => |f z|) := hf_meas.abs
  have hnonneg_abs : ∀ z, 0 ≤ |f z| := fun z => abs_nonneg _
  have habs_case :=
    mooGaussianOUHypercontractiveSqrtTwoNonneg_bdd_of_euclideanLogSobolevSq
      hls (fun z => |f z|) habs_meas hnonneg_abs hM_pos hM
  calc
    Gaussian.gaussianMean n (fun z => |gaussianNoiseOp n (1 / Real.sqrt 2) f z| ^ (3 : ℕ))
      ≤
    Gaussian.gaussianMean n (fun z => (gaussianNoiseOp n (1 / Real.sqrt 2) (fun y => |f y|) z) ^ (3 : ℕ)) := by
      let μ := Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
      have hright_meas :
          Measurable (fun z => gaussianNoiseOp n (1 / Real.sqrt 2 : ℝ) (fun y => |f y|) z) := by
        exact (stronglyMeasurable_gaussianNoiseOp n (1 / Real.sqrt 2 : ℝ) (fun y => |f y|) habs_meas).measurable
      have hright_int :
          Integrable (fun z => (gaussianNoiseOp n (1 / Real.sqrt 2 : ℝ) (fun y => |f y|) z) ^ (3 : ℕ)) μ := by
        refine MeasureTheory.Integrable.of_bound (μ := μ) (hright_meas.pow_const 3).aestronglyMeasurable
          (M ^ (3 : ℕ)) ?_
        filter_upwards with z
        have hz_nonneg :
            0 ≤ gaussianNoiseOp n (1 / Real.sqrt 2 : ℝ) (fun y => |f y|) z := by
          simpa [ornsteinUhlenbeck', exp_neg_log_sqrt_two] using
            (ornsteinUhlenbeck'_nonneg
              (n := n) (t := Real.log (Real.sqrt 2)) (f := fun y => |f y|) (x := z) hnonneg_abs)
        have hz_abs :
            |gaussianNoiseOp n (1 / Real.sqrt 2 : ℝ) (fun y => |f y|) z| ≤ M := by
          have hM_abs : ∀ x, |(fun y => |f y|) x| ≤ M := by
            intro x
            simpa [abs_abs] using hM x
          exact Gaussian.abs_gaussianNoiseOp_le_of_abs_le
            (n := n) (ρ := (1 / Real.sqrt 2 : ℝ)) (f := fun y => |f y|) (M := M) hM_abs z
        have hz_le :
            gaussianNoiseOp n (1 / Real.sqrt 2 : ℝ) (fun y => |f y|) z ≤ M := by
          rwa [abs_of_nonneg hz_nonneg] at hz_abs
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hz_nonneg 3)]
        exact pow_le_pow_left₀ hz_nonneg hz_le 3
      unfold Gaussian.gaussianMean _root_.gaussianMean
      refine MeasureTheory.integral_mono_of_nonneg ?_ hright_int ?_
      · exact Filter.Eventually.of_forall (fun z => by
          exact pow_nonneg (abs_nonneg _) 3)
      · exact Filter.Eventually.of_forall (fun z => by
          have hle :
              |gaussianNoiseOp n (1 / Real.sqrt 2 : ℝ) f z| ≤
                gaussianNoiseOp n (1 / Real.sqrt 2 : ℝ) (fun y => |f y|) z := by
            exact abs_gaussianNoiseOp_le_gaussianNoiseOp_abs
              (n := n) (ρ := (1 / Real.sqrt 2 : ℝ)) f z
          exact pow_le_pow_left₀ (abs_nonneg _) hle 3)
    _ ≤
      (Gaussian.gaussianMean n (fun z => ((fun z => |f z|) z) ^ (2 : ℕ))) ^ (3 / 2 : ℝ) :=
        habs_case
    _ =
      (Gaussian.gaussianMean n (fun z => (f z) ^ (2 : ℕ))) ^ (3 / 2 : ℝ) := by
        congr 1
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards with z
        simp [pow_two]

/-- Assuming `GaussianEuclideanLogSobolevSq`, `E[|U_{1/√2} f|³] ≤ E[f²]^{3/2}` for every bounded
measurable `f`. -/
theorem mooGaussianOUHypercontractiveSqrtTwo_of_euclideanLogSobolevSq_of_bdd_exists
    (hls : GaussianEuclideanLogSobolevSq)
    {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_bdd : ∃ M : ℝ, ∀ z, |f z| ≤ M) :
    Gaussian.gaussianMean n (fun z => |gaussianNoiseOp n (1 / Real.sqrt 2) f z| ^ (3 : ℕ)) ≤
      (Gaussian.gaussianMean n (fun z => (f z) ^ (2 : ℕ))) ^ (3 / 2 : ℝ) := by
  rcases hf_bdd with ⟨M, hM⟩
  exact
    mooGaussianOUHypercontractiveSqrtTwo_of_euclideanLogSobolevSq_of_bdd
      hls f hf_meas (M := |M| + 1) (by positivity) (fun z => by
        have hz : |f z| ≤ |M| := le_trans (hM z) (le_abs_self M)
        nlinarith)

end

end Gaussian
