import Gaussian.Hypercontractivity.Aeps.LogSobolevConcrete
import Gaussian.Hypercontractivity.OU.SmoothContinuityClosure
import Gaussian.Hypercontractivity.OU.BoundedReduction
import Gaussian.Hypercontractivity.OU.BoundedEndpoint
import Gaussian.OU.Positivity

/-!
# The Gaussian `L² → L³` estimate for bounded inputs

This file proves the Gaussian Ornstein–Uhlenbeck estimate `E[|U_{1/√2} f|³] ≤ E[f²]^{3/2}` for
every bounded measurable `f` (`mooGaussianOUHypercontractiveSqrtTwo_of_bdd_exists_theorem`),
without log-Sobolev hypotheses. For smooth inputs, the local derivative and entropy inequality
of `Gaussian.Hypercontractivity.Aeps.LogSobolevConcrete` gives the Gross–Nelson differential
inequality `q A_ε' ≤ q' A_ε log A_ε`, hence `Φ_ε' ≤ 0` and the regularized estimate. The
argument then passes to measurable `[0,1]`-valued inputs by smoothing with `P_s`, removes the
regularization `ε`, rescales to nonnegative bounded inputs, and reaches all bounded inputs
through `|U_ρ f| ≤ U_ρ |f|`.

The time variable `T` is arbitrary: the derivative statements hold on every interval `(0, T)`.
-/

namespace Gaussian

open MeasureTheory Gaussian Gaussian

noncomputable section

variable {T : ℝ}

/-- For every smooth input `f`, `ε > 0` and `t ∈ (0, T)`, the regularized moment `A_ε` has a
derivative `A'` at `t`, `A_ε(t) > 0`, and `q(t) A' ≤ q'(t) A_ε(t) log A_ε(t)`. -/
theorem mooGaussianGrossNelsonAεLogBound_smooth_theorem :
    ∀ {n : ℕ} (f : (Fin n → ℝ) → ℝ) (ε : ℝ),
      MooGaussianAεSmoothInput n f →
      0 < ε →
      ∀ t ∈ Set.Ioo (0 : ℝ) T,
        ∃ A',
          HasDerivAt (gaussianAε n f ε) A' t ∧
          0 < gaussianAε n f ε t ∧
          gaussianGrossQ t * A' ≤
            deriv gaussianGrossQ t * gaussianAε n f ε t * Real.log (gaussianAε n f ε t) := by
  intro n f ε hsmooth hε t ht
  rcases mooGaussianAεLocalSmoothStep_theorem (n := n) f ε hsmooth hε t ht with
    ⟨A', D, hA', hAeq, hEnt⟩
  have hf_nonneg : ∀ x, 0 ≤ f x := fun x => (hsmooth.range x).1
  have hAint :
      Integrable (fun x => (gaussianUε n f ε t x) ^ gaussianGrossQ t) (Gaussian.gaussianPi n) :=
    gaussianAε_integrable_of_smoothInput hsmooth hε ⟨le_of_lt ht.1, le_of_lt ht.2⟩
  have hApos : 0 < gaussianAε n f ε t :=
    gaussianAε_pos (n := n) (f := f) (ε := ε) (t := t) hf_nonneg hε hAint
  refine ⟨A', hA', hApos, ?_⟩
  have hu_pos : ∀ x, 0 < gaussianUε n f ε t x := gaussianUε_pos hf_nonneg hε
  have hqprime_nonneg : 0 ≤ deriv gaussianGrossQ t := by
    rw [deriv_gaussianGrossQ_eq_two_mul_sub_one]
    have : 0 ≤ gaussianGrossQ t - 1 := by linarith [gaussianGrossQ_one_lt t]
    positivity
  have hEnt' :
      gaussianGrossQ t *
          gaussianGrossMomentLog n (gaussianUε n f ε t) (gaussianGrossQ t) -
        gaussianAε n f ε t * Real.log (gaussianAε n f ε t) ≤
          ((gaussianGrossQ t)^2 / 2) * D := by
    simpa [gaussianAε, gaussianGrossEntropy_eq hu_pos] using hEnt
  have hmul :=
    mul_le_mul_of_nonneg_left hEnt' hqprime_nonneg
  have hmul' :
      deriv gaussianGrossQ t *
          (gaussianGrossQ t *
            gaussianGrossMomentLog n (gaussianUε n f ε t) (gaussianGrossQ t) -
            gaussianAε n f ε t * Real.log (gaussianAε n f ε t)) ≤
        deriv gaussianGrossQ t * (((gaussianGrossQ t)^2 / 2) * D) := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
  have hmain :
      gaussianGrossQ t * A' ≤
        deriv gaussianGrossQ t * gaussianAε n f ε t * Real.log (gaussianAε n f ε t) := by
    rw [hAeq]
    rw [deriv_gaussianGrossQ_eq_two_mul_sub_one] at hmul'
    have hright :
        (2 * (gaussianGrossQ t - 1)) * (((gaussianGrossQ t)^2 / 2) * D) =
          (gaussianGrossQ t)^2 * (gaussianGrossQ t - 1) * D := by ring
    rw [hright] at hmul'
    have hleft :
        (2 * (gaussianGrossQ t - 1)) *
            (gaussianGrossQ t *
              gaussianGrossMomentLog n (gaussianUε n f ε t) (gaussianGrossQ t) -
              gaussianAε n f ε t * Real.log (gaussianAε n f ε t)) =
          deriv gaussianGrossQ t * gaussianGrossQ t *
              gaussianGrossMomentLog n (gaussianUε n f ε t) (gaussianGrossQ t) -
            deriv gaussianGrossQ t * gaussianAε n f ε t *
              Real.log (gaussianAε n f ε t) := by
      rw [deriv_gaussianGrossQ_eq_two_mul_sub_one]
      ring
    rw [hleft] at hmul'
    linarith
  exact hmain

/-- For every smooth input `f` and `ε > 0`, `Φ_ε' ≤ 0` on `(0, T)`. -/
theorem mooGaussianGrossNelsonDeriv_nonpos_smooth_theorem :
    ∀ {n : ℕ} (f : (Fin n → ℝ) → ℝ) (ε : ℝ),
      MooGaussianAεSmoothInput n f →
      0 < ε →
      ∀ t ∈ Set.Ioo (0 : ℝ) T,
        deriv (gaussianΦε n f ε) t ≤ 0 := by
  intro n f ε hsmooth hε t ht
  rcases mooGaussianGrossNelsonAεLogBound_smooth_theorem
      (n := n) f ε hsmooth hε t ht with
    ⟨A', hA', hApos, hineq⟩
  have hf_nonneg : ∀ x, 0 ≤ f x := fun x => (hsmooth.range x).1
  have hΦ' := deriv_gaussianΦε_eq_of_hasDerivAt_gaussianAε
    (n := n) (f := f) (ε := ε) (t := t) (A' := A') hApos hA'
  have hq_pos : 0 < gaussianGrossQ t := by
    exact lt_trans zero_lt_one (gaussianGrossQ_one_lt t)
  rw [hΦ']
  have hden_pos : 0 < (gaussianGrossQ t) ^ 2 := sq_pos_of_pos hq_pos
  have hAinv_nonneg : 0 ≤ (gaussianAε n f ε t)⁻¹ := by positivity
  have hmul_le :
      (A' / gaussianAε n f ε t) * gaussianGrossQ t ≤
        Real.log (gaussianAε n f ε t) * deriv gaussianGrossQ t := by
    have := mul_le_mul_of_nonneg_right hineq hAinv_nonneg
    have hAinv_mul :
        gaussianGrossQ t * A' * (gaussianAε n f ε t)⁻¹ =
          (A' / gaussianAε n f ε t) * gaussianGrossQ t := by
      field_simp [hApos.ne']
    have hright_mul :
        deriv gaussianGrossQ t * gaussianAε n f ε t *
            Real.log (gaussianAε n f ε t) *
            (gaussianAε n f ε t)⁻¹ =
          Real.log (gaussianAε n f ε t) * deriv gaussianGrossQ t := by
      field_simp [hApos.ne']
    rw [hAinv_mul, hright_mul] at this
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  have hnum_nonpos :
      ((A' / gaussianAε n f ε t) * gaussianGrossQ t -
        Real.log (gaussianAε n f ε t) * deriv gaussianGrossQ t) ≤ 0 := by
    linarith
  exact div_nonpos_of_nonpos_of_nonneg hnum_nonpos (show 0 ≤ (gaussianGrossQ t)^2 by positivity)

/-- For every smooth input `f` and `ε > 0`, `Φ_ε` is differentiable on `(0, T)`. -/
theorem gaussianΦε_differentiableAt_smooth_theorem :
    ∀ {n : ℕ} (f : (Fin n → ℝ) → ℝ) (ε : ℝ),
      MooGaussianAεSmoothInput n f →
      0 < ε →
      ∀ t ∈ Set.Ioo (0 : ℝ) T,
        DifferentiableAt ℝ (gaussianΦε n f ε) t := by
  intro n f ε hsmooth hε t ht
  rcases mooGaussianGrossNelsonAεLogBound_smooth_theorem
      (n := n) f ε hsmooth hε t ht with
    ⟨A', hA', hApos, _⟩
  have hf_nonneg : ∀ x, 0 ≤ f x := fun x => (hsmooth.range x).1
  exact
    (hasDerivAt_gaussianΦε_of_hasDerivAt_gaussianAε
      (n := n) (f := f) (ε := ε) (t := t) (A' := A') hApos hA').differentiableAt

/-- The regularized estimate `‖U_{1/√2} f + ε‖₃ ≤ ‖f + ε‖₂` for every smooth input `f` and
`ε > 0`. -/
theorem mooGaussianOUHypercontractiveSqrtTwoNonnegEps_smooth_theorem :
    ∀ {n : ℕ} (f : (Fin n → ℝ) → ℝ) (ε : ℝ),
      MooGaussianAεSmoothInput n f →
      0 < ε →
      (Gaussian.gaussianMean n
          (fun z => (gaussianNoiseOp n (1 / Real.sqrt 2) f z + ε) ^ (3 : ℝ))) ^ (1 / 3 : ℝ) ≤
        (Gaussian.gaussianMean n (fun z => (f z + ε) ^ (2 : ℝ))) ^ (1 / 2 : ℝ) := by
  intro n f ε hsmooth hε
  have hanti :
      AntitoneOn (gaussianΦε n f ε) (Set.Icc (0 : ℝ) (Real.log (Real.sqrt 2))) := by
    refine antitoneOn_of_deriv_nonpos (D := Set.Icc (0 : ℝ) (Real.log (Real.sqrt 2)))
      (convex_Icc _ _) ?_ ?_ ?_
    · exact mooGaussianGrossNelsonSmoothContinuousOn_theorem log_sqrt_two_pos f ε hsmooth hε
    · intro t ht
      have ht' : t ∈ Set.Ioo (0 : ℝ) (Real.log (Real.sqrt 2)) := by
        simpa [interior_Icc] using ht
      exact (gaussianΦε_differentiableAt_smooth_theorem f ε hsmooth hε t ht').differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Set.Ioo (0 : ℝ) (Real.log (Real.sqrt 2)) := by
        simpa [interior_Icc] using ht
      exact mooGaussianGrossNelsonDeriv_nonpos_smooth_theorem f ε hsmooth hε t ht'
  have hf_nonneg : ∀ x, 0 ≤ f x := fun x => (hsmooth.range x).1
  have hA0 :
      0 < gaussianAε n f ε 0 := by
    have hAint :
        Integrable (fun x => (gaussianUε n f ε 0 x) ^ gaussianGrossQ 0) (Gaussian.gaussianPi n) :=
      gaussianAε_integrable_of_smoothInput hsmooth hε ⟨le_rfl, log_sqrt_two_nonneg⟩
    exact gaussianAε_pos (n := n) (f := f) (ε := ε) (t := 0) hf_nonneg hε hAint
  have hAT :
      0 < gaussianAε n f ε (Real.log (Real.sqrt 2)) := by
    have hAint :
        Integrable
          (fun x => (gaussianUε n f ε (Real.log (Real.sqrt 2)) x) ^
            gaussianGrossQ (Real.log (Real.sqrt 2))) (Gaussian.gaussianPi n) :=
      gaussianAε_integrable_of_smoothInput hsmooth hε ⟨log_sqrt_two_nonneg, le_rfl⟩
    exact
      gaussianAε_pos (n := n) (f := f) (ε := ε) (t := Real.log (Real.sqrt 2)) hf_nonneg hε hAint
  have hΦ :
      gaussianΦε n f ε (Real.log (Real.sqrt 2)) ≤ gaussianΦε n f ε 0 := by
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (Real.log (Real.sqrt 2)) := by
      constructor
      · rfl
      · exact log_sqrt_two_nonneg
    have hT : Real.log (Real.sqrt 2) ∈ Set.Icc (0 : ℝ) (Real.log (Real.sqrt 2)) := by
      constructor <;> simp [log_sqrt_two_nonneg]
    exact hanti h0 hT log_sqrt_two_nonneg
  have hA :=
    gaussianAε_rpow_le_of_gaussianΦε_le (n := n) (f := f) (ε := ε)
      hAT hA0 hΦ
  have hleft :
      (gaussianAε n f ε (Real.log (Real.sqrt 2))) ^ (1 / gaussianGrossQ (Real.log (Real.sqrt 2))) =
        (Gaussian.gaussianMean n (fun z =>
          (gaussianNoiseOp n (1 / Real.sqrt 2) f z + ε) ^ (3 : ℝ))) ^ (1 / 3 : ℝ) := by
    rw [gaussianGrossQ_log_sqrt_two]
    congr 1
    unfold gaussianAε gaussianUε ornsteinUhlenbeck'
    congr 1
    funext z
    simp [gaussianGrossQ_log_sqrt_two, exp_neg_log_sqrt_two]
  have hright :
      (gaussianAε n f ε 0) ^ (1 / gaussianGrossQ 0) =
        (Gaussian.gaussianMean n (fun z => (f z + ε) ^ (2 : ℝ))) ^ (1 / 2 : ℝ) := by
    rw [gaussianGrossQ_zero]
    unfold gaussianAε gaussianUε ornsteinUhlenbeck'
    simp [gaussianNoiseOp, Gaussian.gaussianMean, gaussianGrossQ_zero]
  rw [hleft, hright] at hA
  exact hA

/-- For measurable `[0,1]`-valued `f`, `s > 0` and `ε > 0`:
`‖P_{log √2 + s} f + ε‖₃ ≤ ‖P_s f + ε‖₂`. -/
theorem mooGaussianOUHypercontractiveSqrtTwoNonnegEps_ornsteinUhlenbeck_theorem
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
  have hmain := mooGaussianOUHypercontractiveSqrtTwoNonnegEps_smooth_theorem g ε hsmooth hε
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
  have hsem' :
      gaussianNoiseOp n (1 / Real.sqrt 2) g =
        ornsteinUhlenbeck' n (Real.log (Real.sqrt 2) + s) f := by
    funext z
    have hz := congrArg (fun F => F z) hsem
    simpa [g, ornsteinUhlenbeck', exp_neg_log_sqrt_two] using hz
  rw [hsem'] at hmain
  simpa [g] using hmain

/-- The regularized estimate `‖P_{log √2} f + ε‖₃ ≤ ‖f + ε‖₂` for measurable `[0,1]`-valued `f`
and `ε > 0`. -/
theorem mooGaussianOUHypercontractiveSqrtTwoNonnegEps_of_range01_theorem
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
      Filter.Tendsto lhsMoment (nhdsWithin 0 (Set.Ioi 0)) (nhds (lhsMoment 0)) := by
    simpa [lhsMoment] using
      tendsto_gaussianMean_shift_cube_ornsteinUhlenbeck_log_sqrt_two_at_zero_of_range01
        (f := f) (ε := ε) hf_meas hf_range hε.le
  have hrhs :
      Filter.Tendsto rhsMoment (nhdsWithin 0 (Set.Ioi 0)) (nhds (rhsMoment 0)) := by
    simpa [rhsMoment, Gaussian.RobustBorell.BorellTex.ornsteinUhlenbeck'_at_zero] using
      tendsto_gaussianMean_shift_sq_ornsteinUhlenbeck_at_zero_of_range01
        (f := f) (ε := ε) hf_meas hf_range hε.le
  have hlhs_rpow :
      Filter.Tendsto (fun s => lhsMoment s ^ (1 / 3 : ℝ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (lhsMoment 0 ^ (1 / 3 : ℝ))) := by
    exact (Real.continuousAt_rpow_const _ _ (Or.inr (by positivity))).tendsto.comp hlhs
  have hrhs_rpow :
      Filter.Tendsto (fun s => rhsMoment s ^ (1 / 2 : ℝ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (rhsMoment 0 ^ (1 / 2 : ℝ))) := by
    exact (Real.continuousAt_rpow_const _ _ (Or.inr (by positivity))).tendsto.comp hrhs
  have hineq :
      ∀ᶠ s in nhdsWithin 0 (Set.Ioi 0), lhsMoment s ^ (1 / 3 : ℝ) ≤ rhsMoment s ^ (1 / 2 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    simpa [lhsMoment, rhsMoment] using
      mooGaussianOUHypercontractiveSqrtTwoNonnegEps_ornsteinUhlenbeck_theorem
        f ε s hf_meas hf_range (by simpa using hs) hε
  have hlim := le_of_tendsto_of_tendsto hlhs_rpow hrhs_rpow hineq
  simpa [lhsMoment, rhsMoment, Gaussian.RobustBorell.BorellTex.ornsteinUhlenbeck'_at_zero] using hlim

/-- `E[(U_{1/√2} f)³] ≤ E[f²]^{3/2}` for every measurable `f` with values in `[0,1]`. -/
theorem mooGaussianOUHypercontractiveSqrtTwoNonneg_range01_theorem
    {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ z, 0 ≤ f z ∧ f z ≤ 1) :
    Gaussian.gaussianMean n (fun z => (gaussianNoiseOp n (1 / Real.sqrt 2) f z) ^ (3 : ℕ)) ≤
      (Gaussian.gaussianMean n (fun z => (f z) ^ (2 : ℕ))) ^ (3 / 2 : ℝ) := by
  let g : (Fin n → ℝ) → ℝ := ornsteinUhlenbeck' n (Real.log (Real.sqrt 2)) f
  have hg_meas : Measurable g := by
    simpa [g] using Gaussian.measurable_ornsteinUhlenbeck'
      (n := n) (t := Real.log (Real.sqrt 2)) (f := f) hf_meas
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
    have hMom := tendsto_gaussianMean_shift_cube_at_zero_of_range01 hg_meas hg_range
    have : Filter.Tendsto (fun ε => (Gaussian.gaussianMean n (fun z => (g z + ε) ^ (3 : ℕ))) ^ (1 / 3 : ℝ))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((Gaussian.gaussianMean n (fun z => g z ^ (3 : ℕ))) ^ (1 / 3 : ℝ))) := by
      exact (Real.continuousAt_rpow_const _ _ (Or.inr (by positivity))).tendsto.comp hMom
    simpa [lhs] using this
  have hrhs :
      Filter.Tendsto rhs (nhdsWithin 0 (Set.Ioi 0)) (nhds (rhs 0)) := by
    have hMom := tendsto_gaussianMean_shift_sq_at_zero_of_range01 hf_meas hf_range
    have : Filter.Tendsto (fun ε => (Gaussian.gaussianMean n (fun z => (f z + ε) ^ (2 : ℕ))) ^ (1 / 2 : ℝ))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((Gaussian.gaussianMean n (fun z => f z ^ (2 : ℕ))) ^ (1 / 2 : ℝ))) := by
      exact (Real.continuousAt_rpow_const _ _ (Or.inr (by positivity))).tendsto.comp hMom
    simpa [rhs] using this
  have hineq :
      ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), lhs ε ≤ rhs ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simpa [lhs, rhs] using
      mooGaussianOUHypercontractiveSqrtTwoNonnegEps_of_range01_theorem
        f ε hf_meas hf_range (by simpa using hε)
  have hlim := le_of_tendsto_of_tendsto hlhs hrhs hineq
  have hroot :
      (Gaussian.gaussianMean n (fun z => (gaussianNoiseOp n (1 / Real.sqrt 2) f z) ^ (3 : ℕ))) ^ (1 / 3 : ℝ) ≤
        (Gaussian.gaussianMean n (fun z => (f z) ^ (2 : ℕ))) ^ (1 / 2 : ℝ) := by
    simpa [lhs, rhs, g, ornsteinUhlenbeck', exp_neg_log_sqrt_two] using hlim
  have hnonneg :
      0 ≤ Gaussian.gaussianMean n (fun z => (gaussianNoiseOp n (1 / Real.sqrt 2) f z) ^ (3 : ℕ)) := by
    refine integral_nonneg ?_
    intro z
    simpa [ornsteinUhlenbeck', exp_neg_log_sqrt_two] using
      pow_nonneg
        (ornsteinUhlenbeck'_nonneg (n := n) (t := Real.log (Real.sqrt 2))
          (f := f) (x := z) (fun x => (hf_range x).1)) 3
  calc
    Gaussian.gaussianMean n (fun z => (gaussianNoiseOp n (1 / Real.sqrt 2) f z) ^ (3 : ℕ))
        = ((Gaussian.gaussianMean n (fun z => (gaussianNoiseOp n (1 / Real.sqrt 2) f z) ^ (3 : ℕ))) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) := by
            have hA :
                ((Gaussian.gaussianMean n (fun z => (gaussianNoiseOp n (1 / Real.sqrt 2) f z) ^ (3 : ℕ))) ^
                    (1 / 3 : ℝ)) ^ (3 : ℕ) =
                  Gaussian.gaussianMean n (fun z => (gaussianNoiseOp n (1 / Real.sqrt 2) f z) ^ (3 : ℕ)) := by
              simpa [one_div] using
                (Real.rpow_inv_natCast_pow hnonneg (show (3 : ℕ) ≠ 0 by norm_num))
            exact hA.symm
    _ ≤ ((Gaussian.gaussianMean n (fun z => (f z) ^ (2 : ℕ))) ^ (1 / 2 : ℝ)) ^ (3 : ℕ) := by
          exact pow_le_pow_left₀ (Real.rpow_nonneg hnonneg _) hroot 3
    _ = (Gaussian.gaussianMean n (fun z => (f z) ^ (2 : ℕ))) ^ (3 / 2 : ℝ) := by
          have hA0 : 0 ≤ Gaussian.gaussianMean n (fun z => (f z) ^ (2 : ℕ)) := by
            refine integral_nonneg ?_
            intro z
            positivity
          rw [← Real.rpow_natCast, ← Real.rpow_mul]
          norm_num
          exact hA0

/-- `E[(U_{1/√2} f)³]^{1/3} ≤ E[f²]^{1/2}` for every measurable `f` with values in `[0,1]`. -/
theorem mooGaussianOUHypercontractiveSqrtTwoNonneg_range01_root_theorem
    {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ z, 0 ≤ f z ∧ f z ≤ 1) :
    (Gaussian.gaussianMean n (fun z => (gaussianNoiseOp n (1 / Real.sqrt 2) f z) ^ (3 : ℕ))) ^ (1 / 3 : ℝ) ≤
      (Gaussian.gaussianMean n (fun z => (f z) ^ (2 : ℕ))) ^ (1 / 2 : ℝ) := by
  have hmain := mooGaussianOUHypercontractiveSqrtTwoNonneg_range01_theorem f hf_meas hf_range
  have hnonneg :
      0 ≤ Gaussian.gaussianMean n (fun z => (gaussianNoiseOp n (1 / Real.sqrt 2) f z) ^ (3 : ℕ)) := by
    refine integral_nonneg ?_
    intro z
    simpa [ornsteinUhlenbeck', exp_neg_log_sqrt_two] using
      pow_nonneg
        (ornsteinUhlenbeck'_nonneg (n := n) (t := Real.log (Real.sqrt 2))
          (f := f) (x := z) (fun x => (hf_range x).1)) 3
  calc
    (Gaussian.gaussianMean n (fun z => (gaussianNoiseOp n (1 / Real.sqrt 2) f z) ^ (3 : ℕ))) ^ (1 / 3 : ℝ)
        ≤ ((Gaussian.gaussianMean n (fun z => (f z) ^ (2 : ℕ))) ^ (3 / 2 : ℝ)) ^ (1 / 3 : ℝ) := by
            exact Real.rpow_le_rpow hnonneg hmain (by positivity)
    _ = (Gaussian.gaussianMean n (fun z => (f z) ^ (2 : ℕ))) ^ (1 / 2 : ℝ) := by
          have hA0 : 0 ≤ Gaussian.gaussianMean n (fun z => (f z) ^ (2 : ℕ)) := by
            refine integral_nonneg ?_
            intro z
            positivity
          have hA :
              (((Gaussian.gaussianMean n (fun z => (f z) ^ (2 : ℕ))) ^ (3 / 2 : ℝ)) ^ (1 / 3 : ℝ)) =
                (Gaussian.gaussianMean n (fun z => (f z) ^ (2 : ℕ))) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_mul]
            norm_num
            exact hA0
          exact hA

/-- `E[(U_{1/√2} f)³]^{1/3} ≤ E[f²]^{1/2}` for every measurable `f` with `0 ≤ f ≤ M`. -/
theorem mooGaussianOUHypercontractiveSqrtTwoNonneg_bdd_root_theorem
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
  have hscaled := mooGaussianOUHypercontractiveSqrtTwoNonneg_range01_root_theorem g hg_meas hg_range
  have hleft :
      (Gaussian.gaussianMean n (fun z => (gaussianNoiseOp n (1 / Real.sqrt 2) g z) ^ (3 : ℕ))) ^ (1 / 3 : ℝ) =
        c * (Gaussian.gaussianMean n (fun z => (gaussianNoiseOp n (1 / Real.sqrt 2) f z) ^ (3 : ℕ))) ^ (1 / 3 : ℝ) := by
    rw [gaussianNoiseOp_const_mul, gaussianMean_cube_const_mul]
    have hA0 :
      0 ≤ Gaussian.gaussianMean n (fun z => (gaussianNoiseOp n (1 / Real.sqrt 2) f z) ^ (3 : ℕ)) := by
      refine integral_nonneg ?_
      intro z
      simpa [ornsteinUhlenbeck', exp_neg_log_sqrt_two] using
        pow_nonneg
          (ornsteinUhlenbeck'_nonneg (n := n) (t := Real.log (Real.sqrt 2))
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
      positivity
    rw [Real.mul_rpow (pow_nonneg hc_nonneg _) hA0]
    rw [show (c ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = c by
      simpa [one_div] using
        (Real.pow_rpow_inv_natCast hc_nonneg (show (2 : ℕ) ≠ 0 by norm_num))]
  rw [hleft, hright] at hscaled
  exact le_of_mul_le_mul_left hscaled hc_pos

/-- `E[(U_{1/√2} f)³] ≤ E[f²]^{3/2}` for every measurable `f` with `0 ≤ f ≤ M`. -/
theorem mooGaussianOUHypercontractiveSqrtTwoNonneg_bdd_theorem
    {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_nonneg : ∀ z, 0 ≤ f z)
    {M : ℝ} (hM_pos : 0 < M)
    (hM : ∀ z, f z ≤ M) :
    Gaussian.gaussianMean n (fun z => (gaussianNoiseOp n (1 / Real.sqrt 2) f z) ^ (3 : ℕ)) ≤
      (Gaussian.gaussianMean n (fun z => (f z) ^ (2 : ℕ))) ^ (3 / 2 : ℝ) := by
  have hroot := mooGaussianOUHypercontractiveSqrtTwoNonneg_bdd_root_theorem f hf_meas hf_nonneg hM_pos hM
  have hnonneg :
      0 ≤ (Gaussian.gaussianMean n (fun z => (gaussianNoiseOp n (1 / Real.sqrt 2) f z) ^ (3 : ℕ))) ^ (1 / 3 : ℝ) := by
    have hA0 :
        0 ≤ Gaussian.gaussianMean n (fun z => (gaussianNoiseOp n (1 / Real.sqrt 2) f z) ^ (3 : ℕ)) := by
      refine integral_nonneg ?_
      intro z
      simpa [ornsteinUhlenbeck', exp_neg_log_sqrt_two] using
        pow_nonneg
          (ornsteinUhlenbeck'_nonneg (n := n) (t := Real.log (Real.sqrt 2))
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
                pow_nonneg
                  (ornsteinUhlenbeck'_nonneg (n := n) (t := Real.log (Real.sqrt 2))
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
            positivity
          rw [← Real.rpow_natCast, ← Real.rpow_mul]
          norm_num
          exact hB0

/-- `E[|U_{1/√2} f|³] ≤ E[f²]^{3/2}` for every measurable `f` with `|f| ≤ M`, `M > 0`. -/
theorem mooGaussianOUHypercontractiveSqrtTwo_of_bdd_theorem
    {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    {M : ℝ} (hM_pos : 0 < M)
    (hM : ∀ z, |f z| ≤ M) :
    Gaussian.gaussianMean n (fun z => |gaussianNoiseOp n (1 / Real.sqrt 2) f z| ^ (3 : ℕ)) ≤
      (Gaussian.gaussianMean n (fun z => (f z) ^ (2 : ℕ))) ^ (3 / 2 : ℝ) := by
  have habs_meas : Measurable (fun z => |f z|) := hf_meas.abs
  have hnonneg_abs : ∀ z, 0 ≤ |f z| := fun z => abs_nonneg _
  have habs_case :=
    mooGaussianOUHypercontractiveSqrtTwoNonneg_bdd_theorem
      (fun z => |f z|) habs_meas hnonneg_abs hM_pos hM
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
    have hz_pow :
        (gaussianNoiseOp n (1 / Real.sqrt 2 : ℝ) (fun y => |f y|) z) ^ (3 : ℕ) ≤ M ^ (3 : ℕ) := by
      exact pow_le_pow_left₀ hz_nonneg hz_le 3
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hz_nonneg 3)]
    exact hz_pow
  calc
    Gaussian.gaussianMean n (fun z => |gaussianNoiseOp n (1 / Real.sqrt 2) f z| ^ (3 : ℕ))
      ≤ Gaussian.gaussianMean n (fun z => (gaussianNoiseOp n (1 / Real.sqrt 2) (fun y => |f y|) z) ^ (3 : ℕ)) := by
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
    _ ≤ (Gaussian.gaussianMean n (fun z => ((fun z => |f z|) z) ^ (2 : ℕ))) ^ (3 / 2 : ℝ) := habs_case
    _ = (Gaussian.gaussianMean n (fun z => (f z) ^ (2 : ℕ))) ^ (3 / 2 : ℝ) := by
        congr 1
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards with z
        simp [pow_two]

/-- The Gaussian `L² → L³` hypercontractive estimate at `ρ = 1/√2` for bounded inputs:
`E[|U_{1/√2} f|³] ≤ E[f²]^{3/2}` for every bounded measurable `f`. -/
theorem mooGaussianOUHypercontractiveSqrtTwo_of_bdd_exists_theorem
    {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_bdd : ∃ M : ℝ, ∀ z, |f z| ≤ M) :
    Gaussian.gaussianMean n (fun z => |gaussianNoiseOp n (1 / Real.sqrt 2) f z| ^ (3 : ℕ)) ≤
      (Gaussian.gaussianMean n (fun z => (f z) ^ (2 : ℕ))) ^ (3 / 2 : ℝ) := by
  rcases hf_bdd with ⟨M, hM⟩
  exact mooGaussianOUHypercontractiveSqrtTwo_of_bdd_theorem
    f hf_meas (M := |M| + 1) (by positivity) (fun z => by
      have hz := hM z
      have hMabs : M ≤ |M| := le_abs_self M
      linarith)

end

end Gaussian
