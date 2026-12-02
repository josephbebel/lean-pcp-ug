import Gaussian.Hypercontractivity.OU.SmoothEndgame
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Continuity of `A_ε` from pointwise continuity

For smooth inputs the integrand `(P_s f(x) + ε)^{q(s)}` of `A_ε(s)` is bounded by
`(1 + ε)^{q(T)}` for `s ∈ [0, T]`, so by dominated convergence its pointwise continuity in `s`
gives continuity of `A_ε` on `[0, T]`, and then of `Φ_ε = log A_ε / q`.
-/

namespace Gaussian

open MeasureTheory Gaussian Gaussian

noncomputable section

variable {T : ℝ}

/-- Pointwise continuity of the integrand: for every smooth input `f`, `ε > 0` and point `x`,
`s ↦ (P_s f(x) + ε)^{q(s)}` is continuous on `[0, T]`. -/
def MooGaussianGrossNelsonSmoothPointwiseAContinuousOn (T : ℝ) : Prop :=
  ∀ {n : ℕ} (f : (Fin n → ℝ) → ℝ) (ε : ℝ),
    MooGaussianAεSmoothInput n f →
    0 < ε →
    ∀ x : Gaussian.GaussianSpaceEuc n,
      ContinuousOn
        (fun s => gaussianAεPointwiseIntegrand n f ε s x)
        (Set.Icc (0 : ℝ) T)

/-- Continuity of the regularized moment: for every smooth input `f` and `ε > 0`, `A_ε` is
continuous on `[0, T]`. -/
def MooGaussianGrossNelsonSmoothAContinuousOn (T : ℝ) : Prop :=
  ∀ {n : ℕ} (f : (Fin n → ℝ) → ℝ) (ε : ℝ),
    MooGaussianAεSmoothInput n f →
    0 < ε →
    ContinuousOn (gaussianAε n f ε) (Set.Icc (0 : ℝ) T)

lemma aestronglyMeasurable_gaussianAεPointwiseIntegrand
    {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ε s : ℝ}
    (hsmooth : MooGaussianAεSmoothInput n f)
    (hs : s ∈ Set.Icc (0 : ℝ) T) :
    AEStronglyMeasurable
      (gaussianAεPointwiseIntegrand n f ε s) (Gaussian.gaussianMeasureEuc n) := by
  by_cases hs0 : s = 0
  · subst hs0
    have hf_cont :
        Continuous (fun x : Gaussian.GaussianSpaceEuc n => f x.ofLp) := by
      exact hsmooth.smooth.continuous.comp
        (PiLp.continuous_ofLp (p := 2) (ι := Fin n) (β := fun _ => ℝ))
    have hpow_cont :
        Continuous (fun y : ℝ => y ^ (2 : ℝ)) := by
      simpa using Real.continuous_rpow_const (show (0 : ℝ) ≤ 2 by norm_num)
    have hcont :
        Continuous (gaussianAεPointwiseIntegrand n f ε 0) := by
      have hzero :
          gaussianAεPointwiseIntegrand n f ε 0 =
            fun x : Gaussian.GaussianSpaceEuc n => (f x.ofLp + ε) ^ (2 : ℝ) := by
        funext x
        simp [gaussianAεPointwiseIntegrand, gaussianUεEuc, gaussianUε,
          ornsteinUhlenbeck', gaussianNoiseOp_one, gaussianGrossQ_zero]
      rw [hzero]
      exact hpow_cont.comp (hf_cont.add continuous_const)
    exact hcont.aestronglyMeasurable
  · have hs_pos : 0 < s := by
      rcases hs with ⟨hs0', _⟩
      exact lt_of_le_of_ne hs0' (Ne.symm hs0)
    have hu_cont : Continuous (gaussianUεEuc n f ε s) := by
      exact (gaussianUεEuc_contDiff_one_of_smoothInput hsmooth).continuous
    have hq_nonneg : 0 ≤ gaussianGrossQ s := by
      linarith [gaussianGrossQ_one_lt s]
    have hcont :
        Continuous (gaussianAεPointwiseIntegrand n f ε s) := by
      change Continuous
        (fun x : Gaussian.GaussianSpaceEuc n => (gaussianUεEuc n f ε s x) ^ gaussianGrossQ s)
      exact (Real.continuous_rpow_const hq_nonneg).comp hu_cont
    exact hcont.aestronglyMeasurable

/-- For a smooth input and `s ∈ [0, T]`, the integrand `(P_s f + ε)^{q(s)}` is bounded by
`(1 + ε)^{q(T)}`. -/
lemma norm_gaussianAεPointwiseIntegrand_le_const
    {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ε s : ℝ}
    (hsmooth : MooGaussianAεSmoothInput n f)
    (hε : 0 < ε)
    (hs : s ∈ Set.Icc (0 : ℝ) T) :
    ∀ x : Gaussian.GaussianSpaceEuc n,
      ‖gaussianAεPointwiseIntegrand n f ε s x‖ ≤ (1 + ε) ^ gaussianGrossQ T := by
  intro x
  have hu_range := gaussianUεEuc_range (n := n) (f := f) (ε := ε) (t := s) hsmooth x
  have hu_nonneg : 0 ≤ gaussianUεEuc n f ε s x := le_trans hε.le hu_range.1
  have hq_le : gaussianGrossQ s ≤ gaussianGrossQ T := gaussianGrossQ_le_of_le hs.2
  have hpow_le :
      (gaussianUεEuc n f ε s x) ^ gaussianGrossQ s ≤ (1 + ε) ^ gaussianGrossQ T := by
    have hbase : 1 ≤ 1 + ε := by
      linarith
    have hq_nonneg : 0 ≤ gaussianGrossQ s := by
      linarith [gaussianGrossQ_one_lt s]
    calc
      (gaussianUεEuc n f ε s x) ^ gaussianGrossQ s
          ≤ (1 + ε) ^ gaussianGrossQ s := by
            exact Real.rpow_le_rpow hu_nonneg hu_range.2 hq_nonneg
      _ ≤ (1 + ε) ^ gaussianGrossQ T := by
            exact Real.rpow_le_rpow_of_exponent_le hbase hq_le
  have hnonneg :
      0 ≤ gaussianAεPointwiseIntegrand n f ε s x := by
    exact Real.rpow_nonneg hu_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  exact hpow_le

/-- Pointwise continuity of the integrand implies continuity of `A_ε` on `[0, T]`. -/
theorem mooGaussianGrossNelsonSmoothAContinuousOn_of_pointwiseContinuousOn
    (hpoint : MooGaussianGrossNelsonSmoothPointwiseAContinuousOn T) :
    MooGaussianGrossNelsonSmoothAContinuousOn T := by
  intro n f ε hsmooth hε
  let D : Set ℝ := Set.Icc (0 : ℝ) T
  let F : ℝ → Gaussian.GaussianSpaceEuc n → ℝ := gaussianAεPointwiseIntegrand n f ε
  have : IsProbabilityMeasure (Gaussian.gaussianMeasureEuc n) := by
    unfold Gaussian.gaussianMeasureEuc Gaussian.gaussianPiEuclidean
    infer_instance
  have hbound_int : Integrable (fun _ : Gaussian.GaussianSpaceEuc n => (1 + ε) ^ gaussianGrossQ T)
      (Gaussian.gaussianMeasureEuc n) := by
    simp
  have hcont_int :
      ContinuousOn (fun s : ℝ => ∫ x, F s x ∂Gaussian.gaussianMeasureEuc n) D := by
    refine MeasureTheory.continuousOn_of_dominated
      (μ := Gaussian.gaussianMeasureEuc n) (F := F) (bound := fun _ => (1 + ε) ^ gaussianGrossQ T) (s := D)
      ?_ ?_ hbound_int ?_
    · intro s hs
      exact aestronglyMeasurable_gaussianAεPointwiseIntegrand hsmooth hs
    · intro s hs
      refine ae_of_all _ ?_
      intro x
      exact norm_gaussianAεPointwiseIntegrand_le_const hsmooth hε hs x
    · refine ae_of_all _ ?_
      intro x
      exact hpoint f ε hsmooth hε x
  have hAeq :
      gaussianAε n f ε = fun s => ∫ x, F s x ∂Gaussian.gaussianMeasureEuc n := by
    funext s
    change gaussianAε n f ε s =
      ∫ x, gaussianAεPointwiseIntegrand n f ε s x ∂Gaussian.gaussianMeasureEuc n
    unfold gaussianAεPointwiseIntegrand
    exact gaussianAε_eq_integral_euc (n := n) (f := f) (ε := ε) (t := s)
  simpa [D] using (hAeq ▸ hcont_int)

/-- Continuity of `A_ε` on `[0, T]` implies continuity of `Φ_ε` on `[0, T]`
(`MooGaussianGrossNelsonSmoothContinuousOn`). -/
theorem mooGaussianGrossNelsonSmoothContinuousOn_of_AContinuousOn
    (hA : MooGaussianGrossNelsonSmoothAContinuousOn T) :
    MooGaussianGrossNelsonSmoothContinuousOn T := by
  intro n f ε hsmooth hε
  have hAcont :
      ContinuousOn (gaussianAε n f ε) (Set.Icc (0 : ℝ) T) :=
    hA f ε hsmooth hε
  have hlog :
      ContinuousOn (fun t => Real.log (gaussianAε n f ε t))
        (Set.Icc (0 : ℝ) T) := by
    apply hAcont.log
    intro t ht
    have hAint :
        Integrable (fun x => (gaussianUε n f ε t x) ^ gaussianGrossQ t) (Gaussian.gaussianPi n) :=
      gaussianAε_integrable_of_smoothInput hsmooth hε ht
    exact
      (gaussianAε_pos (n := n) (f := f) (ε := ε) (t := t)
        (fun x => (hsmooth.range x).1) hε hAint).ne'
  have hq_cont :
      ContinuousOn gaussianGrossQ (Set.Icc (0 : ℝ) T) := by
    exact (continuous_const.add (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
  have hq_ne :
      ∀ t ∈ Set.Icc (0 : ℝ) T, gaussianGrossQ t ≠ 0 := by
    intro t ht
    exact gaussianGrossQ_ne_zero t
  change ContinuousOn
    (fun t => Real.log (gaussianAε n f ε t) / gaussianGrossQ t)
    (Set.Icc (0 : ℝ) T)
  exact hlog.div hq_cont hq_ne

end

end Gaussian
