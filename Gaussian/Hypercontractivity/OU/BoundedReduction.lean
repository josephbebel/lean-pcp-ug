import Gaussian.Hypercontractivity.OU.SmoothContinuityClosure
import Gaussian.Measure.Range01.Shift
import Gaussian.OU.Regularization.Main
import Gaussian.Isoperimetry.L1IndicatorApprox
import Gaussian.Isoperimetry.L1SetTransfer
import Gaussian.RobustBorell.Assembly.PartialPullbackL2Dist

/-!
# From smooth to bounded measurable inputs

This file extends the regularized Gaussian Ornstein–Uhlenbeck `L² → L³` estimate at
`ρ = 1/√2` from smooth inputs to measurable `[0,1]`-valued inputs:

* for `s > 0`, `P_s f` is a smooth input
  (`mooGaussianAεSmoothInput_of_ornsteinUhlenbeck_of_range01`);
* the smooth-input estimate applied to `P_s f`, together with `P_{log √2} P_s = P_{log √2 + s}`,
  bounds `‖P_{log √2 + s} f + ε‖₃` by `‖P_s f + ε‖₂`;
* both sides converge as `s → 0⁺`, which gives `‖P_{log √2} f + ε‖₃ ≤ ‖f + ε‖₂`.

The Euclidean Gaussian log-Sobolev inequality in square form (`GaussianEuclideanLogSobolevSq`)
is a hypothesis of these results.

`GaussianEuclideanLogSobolevSq` assumes no integrability and, with Bochner integrals, is false as
stated (see its docstring), so these results are conditional reductions. The unconditional
bounded estimate is `mooGaussianOUHypercontractiveSqrtTwo_of_bdd_exists_theorem`.
-/

namespace Gaussian

open MeasureTheory Gaussian Gaussian

noncomputable section

/-- For measurable `f` with values in `[0,1]` and `s > 0`, the smoothed function `P_s f` is a
smooth input (`MooGaussianAεSmoothInput`). -/
theorem mooGaussianAεSmoothInput_of_ornsteinUhlenbeck_of_range01
    {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    {s : ℝ} (hs : 0 < s) :
    MooGaussianAεSmoothInput n (ornsteinUhlenbeck' n s f) := by
  have hf_bdd : ∃ M : ℝ, ∀ x, ‖f x‖ ≤ M := by
    refine ⟨1, ?_⟩
    intro x
    have hx := hf_range x
    rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
    linarith
  have heps0 : Gaussian.KernelInterior.epsPerturb (n := n) 0 f = f := by
    funext x
    simp [Gaussian.KernelInterior.epsPerturb]
  refine
    { range := ?_
      smooth := ?_
      grad_growth := ?_
      hess_growth := ?_
      third_growth := ?_ }
  · intro x
    simpa [ornsteinUhlenbeck'] using ornsteinUhlenbeck'_range_01 f hf_range s x
  · simpa [Gaussian.Regularization.regularize, heps0] using
      (Gaussian.Regularization.regularize_contDiff (n := n) hf_meas hf_bdd (ε := 0) (t := s) hs)
  · simpa [Gaussian.Regularization.regularize, heps0] using
      (Gaussian.Regularization.regularize_grad_growth (n := n) hf_meas hf_bdd (ε := 0) (t := s) hs)
  · simpa [Gaussian.Regularization.regularize, heps0] using
      (Gaussian.Regularization.regularize_hess_growth (n := n) hf_meas hf_bdd (ε := 0) (t := s) hs)
  · simpa [Gaussian.Regularization.regularize, heps0] using
      (Gaussian.Regularization.regularize_third_growth (n := n) hf_meas hf_bdd (ε := 0) (t := s) hs)

/-- Assuming `GaussianEuclideanLogSobolevSq`, for measurable `[0,1]`-valued `f`, `s > 0` and
`ε > 0`: `‖P_{log √2 + s} f + ε‖₃ ≤ ‖P_s f + ε‖₂`. -/
theorem mooGaussianOUHypercontractiveSqrtTwoNonnegEps_ornsteinUhlenbeck_of_euclideanLogSobolevSq
    (hls : GaussianEuclideanLogSobolevSq)
    {n : ℕ} (f : (Fin n → ℝ) → ℝ) (ε s : ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hs : 0 < s) (hε : 0 < ε) :
    (Gaussian.gaussianMean n
        (fun z => (ornsteinUhlenbeck' n (Real.log (Real.sqrt 2) + s) f z + ε) ^ (3 : ℝ))) ^
        (1 / 3 : ℝ) ≤
      (Gaussian.gaussianMean n
        (fun z => (ornsteinUhlenbeck' n s f z + ε) ^ (2 : ℝ))) ^
        (1 / 2 : ℝ) := by
  let g : (Fin n → ℝ) → ℝ := ornsteinUhlenbeck' n s f
  have hsmooth :
      MooGaussianAεSmoothInput n g :=
    mooGaussianAεSmoothInput_of_ornsteinUhlenbeck_of_range01 hf_meas hf_range hs
  have hmain :=
    mooGaussianOUHypercontractiveSqrtTwoNonnegEps_smooth_of_euclideanLogSobolevSq
      hls g ε hsmooth hε
  have hf_bdd : ∃ M : ℝ, ∀ x, |f x| ≤ M := by
    refine ⟨1, ?_⟩
    intro x
    have hx := hf_range x
    rw [abs_of_nonneg hx.1]
    linarith
  have hsem :=
    Gaussian.RobustBorell.BorellTex.ornsteinUhlenbeck'_semigroup_of_sq_lt_one
      (n := n) (t := Real.log (Real.sqrt 2)) (s := s)
      log_sqrt_two_pos hs f hf_meas hf_bdd
  have hleft :
      Gaussian.gaussianMean n
          (fun z => (gaussianNoiseOp n (1 / Real.sqrt 2) g z + ε) ^ (3 : ℝ)) =
        Gaussian.gaussianMean n
          (fun z => (ornsteinUhlenbeck' n (Real.log (Real.sqrt 2)) g z + ε) ^ (3 : ℝ)) := by
    congr with z
    simp [ornsteinUhlenbeck', exp_neg_log_sqrt_two]
  rw [hleft] at hmain
  rw [show ornsteinUhlenbeck' n (Real.log (Real.sqrt 2)) g =
      ornsteinUhlenbeck' n (Real.log (Real.sqrt 2) + s) f by
      simpa [g] using hsem] at hmain
  simpa [g, ornsteinUhlenbeck'] using hmain

/-- For measurable `[0,1]`-valued `f` and `ε ≥ 0`, `E[(P_s f + ε)²] → E[(f + ε)²]` as
`s → 0⁺`. -/
theorem tendsto_gaussianMean_shift_sq_ornsteinUhlenbeck_at_zero_of_range01
    {n : ℕ} (f : (Fin n → ℝ) → ℝ) (ε : ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hε0 : 0 ≤ ε) :
    Filter.Tendsto
      (fun s => Gaussian.gaussianMean n (fun z => (ornsteinUhlenbeck' n s f z + ε) ^ (2 : ℕ)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Gaussian.gaussianMean n (fun z => (f z + ε) ^ (2 : ℕ)))) := by
  have hf_bdd : ∃ M : ℝ, ∀ x, |f x| ≤ M := by
    refine ⟨1, ?_⟩
    intro x
    have hx := hf_range x
    rw [abs_of_nonneg hx.1]
    linarith
  have hL1 :=
    Gaussian.ornsteinUhlenbeck'_tendsto_L1_at_zero (f := f) hf_meas hf_bdd
  have hupper :
      Filter.Tendsto
        (fun s => 2 * (1 + ε) *
          ∫ x, ‖ornsteinUhlenbeck' n s f x - f x‖
            ∂(Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using (Filter.Tendsto.const_mul (2 * (1 + ε)) hL1)
  have habs :
      Filter.Tendsto
        (fun s =>
          |Gaussian.gaussianMean n (fun z => (ornsteinUhlenbeck' n s f z + ε) ^ (2 : ℕ)) -
            Gaussian.gaussianMean n (fun z => (f z + ε) ^ (2 : ℕ))|)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds) hupper ?_ ?_
    · simp only [Filter.Eventually]
      exact Filter.Eventually.of_forall (fun s =>
        abs_nonneg
          (Gaussian.gaussianMean n (fun z => (ornsteinUhlenbeck' n s f z + ε) ^ (2 : ℕ)) -
            Gaussian.gaussianMean n (fun z => (f z + ε) ^ (2 : ℕ))))
    · refine Filter.Eventually.of_forall ?_
      intro s
      simpa [ornsteinUhlenbeck'] using
        abs_gaussianMean_shift_sq_sub_le_L1_of_range01
          ((stronglyMeasurable_gaussianNoiseOp n (Real.exp (-s)) f hf_meas).measurable)
          hf_meas
          (fun x => ornsteinUhlenbeck'_range_01 f hf_range s x)
          hf_range hε0
  have hsub :
      Filter.Tendsto
        (fun s =>
          Gaussian.gaussianMean n (fun z => (ornsteinUhlenbeck' n s f z + ε) ^ (2 : ℕ)) -
            Gaussian.gaussianMean n (fun z => (f z + ε) ^ (2 : ℕ)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    exact (tendsto_zero_iff_abs_tendsto_zero _).2 habs
  simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hsub.const_add
    (Gaussian.gaussianMean n (fun z => (f z + ε) ^ (2 : ℕ)))

/-- For measurable `[0,1]`-valued `f` and `ε ≥ 0`,
`E[(P_{log √2 + s} f + ε)³] → E[(P_{log √2} f + ε)³]` as `s → 0⁺`. -/
theorem tendsto_gaussianMean_shift_cube_ornsteinUhlenbeck_log_sqrt_two_at_zero_of_range01
    {n : ℕ} (f : (Fin n → ℝ) → ℝ) (ε : ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hε0 : 0 ≤ ε) :
    Filter.Tendsto
      (fun s => Gaussian.gaussianMean n
        (fun z => (ornsteinUhlenbeck' n (Real.log (Real.sqrt 2) + s) f z + ε) ^ (3 : ℕ)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Gaussian.gaussianMean n
        (fun z => (ornsteinUhlenbeck' n (Real.log (Real.sqrt 2)) f z + ε) ^ (3 : ℕ)))) := by
  have hf_bdd : ∃ M : ℝ, ∀ x, |f x| ≤ M := by
    refine ⟨1, ?_⟩
    intro x
    have hx := hf_range x
    rw [abs_of_nonneg hx.1]
    linarith
  have hL1 :=
    Gaussian.ornsteinUhlenbeck'_tendsto_L1_at_zero (f := f) hf_meas hf_bdd
  have hcontract :
      Filter.Tendsto
        (fun s =>
          ∫ x, ‖ornsteinUhlenbeck' n (Real.log (Real.sqrt 2) + s) f x -
              ornsteinUhlenbeck' n (Real.log (Real.sqrt 2)) f x‖
            ∂(Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hbound :
        ∀ s, 0 < s →
          (∫ x, ‖ornsteinUhlenbeck' n (Real.log (Real.sqrt 2) + s) f x -
                ornsteinUhlenbeck' n (Real.log (Real.sqrt 2)) f x‖
              ∂(Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))) ≤
            ∫ x, ‖ornsteinUhlenbeck' n s f x - f x‖
              ∂(Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
      intro s hs
      have hsqrt :
          ornsteinUhlenbeck' n (Real.log (Real.sqrt 2) + s) f =
            ornsteinUhlenbeck' n (Real.log (Real.sqrt 2))
              (ornsteinUhlenbeck' n s f) := by
        symm
        exact Gaussian.RobustBorell.BorellTex.ornsteinUhlenbeck'_semigroup_of_sq_lt_one
          (n := n) (t := Real.log (Real.sqrt 2)) (s := s)
          log_sqrt_two_pos hs f hf_meas hf_bdd
      simpa [hsqrt, Real.norm_eq_abs] using
        Gaussian.ornsteinUhlenbeck'_contraction_L1_of_pos
          (n := n) (f := ornsteinUhlenbeck' n s f) (g := f)
          ((stronglyMeasurable_gaussianNoiseOp n (Real.exp (-s)) f hf_meas).measurable)
          hf_meas
          (by
            refine ⟨1, ?_⟩
            intro x
            have hx := ornsteinUhlenbeck'_range_01 f hf_range s x
            rw [abs_of_nonneg hx.1]
            linarith)
          hf_bdd
          (Real.log (Real.sqrt 2)) log_sqrt_two_pos
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds) hL1 ?_ ?_
    · simpa using Filter.Eventually.of_forall (fun s =>
        integral_nonneg fun x => norm_nonneg
          (ornsteinUhlenbeck' n (Real.log (Real.sqrt 2) + s) f x -
            ornsteinUhlenbeck' n (Real.log (Real.sqrt 2)) f x))
    · refine Filter.mem_of_superset eventually_mem_nhdsWithin ?_
      intro s hs
      exact hbound s hs
  have hupper :
      Filter.Tendsto
        (fun s =>
          3 * (1 + ε) ^ (2 : ℕ) *
            ∫ x, ‖ornsteinUhlenbeck' n (Real.log (Real.sqrt 2) + s) f x -
                ornsteinUhlenbeck' n (Real.log (Real.sqrt 2)) f x‖
              ∂(Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using (Filter.Tendsto.const_mul (3 * (1 + ε) ^ (2 : ℕ)) hcontract)
  have habs :
      Filter.Tendsto
        (fun s =>
          |Gaussian.gaussianMean n
              (fun z => (ornsteinUhlenbeck' n (Real.log (Real.sqrt 2) + s) f z + ε) ^ (3 : ℕ)) -
            Gaussian.gaussianMean n
              (fun z => (ornsteinUhlenbeck' n (Real.log (Real.sqrt 2)) f z + ε) ^ (3 : ℕ))|)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds) hupper ?_ ?_
    · simp only [Filter.Eventually]
      exact Filter.Eventually.of_forall (fun s =>
        abs_nonneg
          (Gaussian.gaussianMean n
              (fun z => (ornsteinUhlenbeck' n (Real.log (Real.sqrt 2) + s) f z + ε) ^ (3 : ℕ)) -
            Gaussian.gaussianMean n
              (fun z => (ornsteinUhlenbeck' n (Real.log (Real.sqrt 2)) f z + ε) ^ (3 : ℕ))))
    · refine Filter.mem_of_superset eventually_mem_nhdsWithin ?_
      intro s hs_pos
      have hs_range :
          ∀ x, 0 ≤ ornsteinUhlenbeck' n (Real.log (Real.sqrt 2) + s) f x ∧
            ornsteinUhlenbeck' n (Real.log (Real.sqrt 2) + s) f x ≤ 1 := by
        intro x
        exact ornsteinUhlenbeck'_range_01 f hf_range (Real.log (Real.sqrt 2) + s) x
      have hT_range :
          ∀ x, 0 ≤ ornsteinUhlenbeck' n (Real.log (Real.sqrt 2)) f x ∧
            ornsteinUhlenbeck' n (Real.log (Real.sqrt 2)) f x ≤ 1 := by
        intro x
        exact ornsteinUhlenbeck'_range_01 f hf_range (Real.log (Real.sqrt 2)) x
      have hfirst :
          |Gaussian.gaussianMean n
              (fun z => (ornsteinUhlenbeck' n (Real.log (Real.sqrt 2) + s) f z + ε) ^ (3 : ℕ)) -
            Gaussian.gaussianMean n
              (fun z => (ornsteinUhlenbeck' n (Real.log (Real.sqrt 2)) f z + ε) ^ (3 : ℕ))| ≤
            3 * (1 + ε) ^ (2 : ℕ) *
              ∫ x, ‖ornsteinUhlenbeck' n (Real.log (Real.sqrt 2) + s) f x -
                  ornsteinUhlenbeck' n (Real.log (Real.sqrt 2)) f x‖
                ∂(Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
        exact abs_gaussianMean_shift_cube_sub_le_L1_of_range01
          ((stronglyMeasurable_gaussianNoiseOp n (Real.exp (-(Real.log (Real.sqrt 2) + s))) f hf_meas).measurable)
          ((stronglyMeasurable_gaussianNoiseOp n (Real.exp (-Real.log (Real.sqrt 2))) f hf_meas).measurable)
          hs_range hT_range hε0
      exact hfirst
  have hsub :
      Filter.Tendsto
        (fun s =>
          Gaussian.gaussianMean n
              (fun z => (ornsteinUhlenbeck' n (Real.log (Real.sqrt 2) + s) f z + ε) ^ (3 : ℕ)) -
            Gaussian.gaussianMean n
              (fun z => (ornsteinUhlenbeck' n (Real.log (Real.sqrt 2)) f z + ε) ^ (3 : ℕ)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    exact (tendsto_zero_iff_abs_tendsto_zero _).2 habs
  simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hsub.const_add
    (Gaussian.gaussianMean n (fun z => (ornsteinUhlenbeck' n (Real.log (Real.sqrt 2)) f z + ε) ^ (3 : ℕ)))

/-- Assuming `GaussianEuclideanLogSobolevSq`, the regularized estimate
`‖P_{log √2} f + ε‖₃ ≤ ‖f + ε‖₂` holds for every measurable `[0,1]`-valued `f` and `ε > 0`. -/
theorem mooGaussianOUHypercontractiveSqrtTwoNonnegEps_of_euclideanLogSobolevSq_of_range01
    (hls : GaussianEuclideanLogSobolevSq)
    {n : ℕ} (f : (Fin n → ℝ) → ℝ) (ε : ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hε : 0 < ε) :
    (Gaussian.gaussianMean n
        (fun z => (ornsteinUhlenbeck' n (Real.log (Real.sqrt 2)) f z + ε) ^ (3 : ℝ))) ^
        (1 / 3 : ℝ) ≤
      (Gaussian.gaussianMean n
        (fun z => (f z + ε) ^ (2 : ℝ))) ^
        (1 / 2 : ℝ) := by
  let lhsMoment : ℝ → ℝ := fun s =>
    Gaussian.gaussianMean n
      (fun z => (ornsteinUhlenbeck' n (Real.log (Real.sqrt 2) + s) f z + ε) ^ (3 : ℕ))
  let rhsMoment : ℝ → ℝ := fun s =>
    Gaussian.gaussianMean n
      (fun z => (ornsteinUhlenbeck' n s f z + ε) ^ (2 : ℕ))
  have hlhs :
      Filter.Tendsto lhsMoment (nhdsWithin 0 (Set.Ioi 0))
        (nhds (lhsMoment 0)) := by
    simpa [lhsMoment] using
      tendsto_gaussianMean_shift_cube_ornsteinUhlenbeck_log_sqrt_two_at_zero_of_range01
        (f := f) (ε := ε) hf_meas hf_range hε.le
  have hrhs :
      Filter.Tendsto rhsMoment (nhdsWithin 0 (Set.Ioi 0))
        (nhds (rhsMoment 0)) := by
    simpa [rhsMoment, ornsteinUhlenbeck', gaussianNoiseOp_one] using
      tendsto_gaussianMean_shift_sq_ornsteinUhlenbeck_at_zero_of_range01
        (f := f) (ε := ε) hf_meas hf_range hε.le
  have hlhs_rpow :
      Filter.Tendsto (fun s => lhsMoment s ^ (1 / 3 : ℝ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (lhsMoment 0 ^ (1 / 3 : ℝ))) := by
    exact (Real.continuousAt_rpow_const (lhsMoment 0) (1 / 3 : ℝ) (Or.inr (by positivity))).tendsto.comp hlhs
  have hrhs_rpow :
      Filter.Tendsto (fun s => rhsMoment s ^ (1 / 2 : ℝ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (rhsMoment 0 ^ (1 / 2 : ℝ))) := by
    exact (Real.continuousAt_rpow_const (rhsMoment 0) (1 / 2 : ℝ) (Or.inr (by positivity))).tendsto.comp hrhs
  have hineq :
      ∀ᶠ s in nhdsWithin 0 (Set.Ioi 0),
        lhsMoment s ^ (1 / 3 : ℝ) ≤ rhsMoment s ^ (1 / 2 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    simpa [lhsMoment, rhsMoment] using
      mooGaussianOUHypercontractiveSqrtTwoNonnegEps_ornsteinUhlenbeck_of_euclideanLogSobolevSq
        hls f ε s hf_meas hf_range (by simpa using hs) hε
  have hlim :=
    le_of_tendsto_of_tendsto hlhs_rpow hrhs_rpow hineq
  simpa [lhsMoment, rhsMoment, ornsteinUhlenbeck', gaussianNoiseOp_one] using hlim
