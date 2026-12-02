import Gaussian.Hypercontractivity.OU.SmoothContinuityReduction
import Gaussian.Hypercontractivity.SqrtTwo
import Gaussian.Isoperimetry.ContinuityAtZero
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.ContinuousOn
import Mathlib.Analysis.Real.Sqrt

/-!
# Continuity of the Gross–Nelson profile for smooth inputs

For every `T > 0`, smooth input `f` and `ε > 0`, the integrand `(P_s f(x) + ε)^{q(s)}` is
continuous in `s ∈ [0, T]` for each `x`; hence `A_ε` and `Φ_ε` are continuous on `[0, T]`.
With this, the regularized `L² → L³` estimate for smooth inputs follows from the Euclidean
log-Sobolev inequality in square form
(`mooGaussianOUHypercontractiveSqrtTwoNonnegEps_smooth_of_euclideanLogSobolevSq`).
-/

namespace Gaussian

open MeasureTheory Gaussian Gaussian

noncomputable section

variable {T : ℝ}

/-- For `T > 0`, the integrand `s ↦ (P_s f(x) + ε)^{q(s)}` is continuous on `[0, T]` for every
smooth input `f`, `ε > 0` and point `x`. -/
theorem mooGaussianGrossNelsonSmoothPointwiseAContinuousOn_theorem (hT : 0 < T) :
    MooGaussianGrossNelsonSmoothPointwiseAContinuousOn T := by
  intro n f ε hsmooth hε x s hs
  by_cases hs0 : s = 0
  · subst hs0
    rw [continuousWithinAt_Icc_iff_Ici hT]
    have hsingle :
        ContinuousWithinAt (fun t => gaussianAεPointwiseIntegrand n f ε t x) ({0} : Set ℝ) 0 := by
      simp
    have hf_cont : Continuous f := hsmooth.smooth.continuous
    have hf_bdd : ∃ B, ∀ y, |f y| ≤ B := by
      refine ⟨1, ?_⟩
      intro y
      have hy := hsmooth.range y
      simpa [abs_of_nonneg hy.1] using hy.2
    have hu_right :
        Filter.Tendsto (fun t => gaussianUεEuc n f ε t x) (nhdsWithin 0 (Set.Ioi 0))
          (nhds (gaussianUεEuc n f ε 0 x)) := by
      have hmain :
          Filter.Tendsto (fun t => ornsteinUhlenbeck' n t f x.ofLp + ε)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (f x.ofLp + ε)) := by
        exact
          (Gaussian.ornsteinUhlenbeck'_tendsto_at_zero_of_bdd_cont
            (n := n) f hf_cont hf_bdd x.ofLp).add_const ε
      simpa [gaussianUεEuc, gaussianUε, ornsteinUhlenbeck', gaussianNoiseOp_one] using hmain
    have hq_right :
        Filter.Tendsto gaussianGrossQ (nhdsWithin 0 (Set.Ioi 0))
          (nhds (gaussianGrossQ 0)) := by
      have hq_cont :
          Filter.Tendsto gaussianGrossQ (nhds 0)
            (nhds (gaussianGrossQ 0)) := by
        exact
          (continuous_const.add
            (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousAt.tendsto
      exact hq_cont.mono_left nhdsWithin_le_nhds
    have h_right :
        Filter.Tendsto (fun t => gaussianAεPointwiseIntegrand n f ε t x) (nhdsWithin 0 (Set.Ioi 0))
          (nhds (gaussianAεPointwiseIntegrand n f ε 0 x)) := by
      have hu_pos : 0 < gaussianUεEuc n f ε 0 x :=
        gaussianUεEuc_pos (n := n) (f := f) (ε := ε) (fun y => (hsmooth.range y).1) hε x
      simpa [gaussianAεPointwiseIntegrand] using
        hu_right.rpow hq_right (Or.inl hu_pos.ne')
    have h_comb :
        Filter.Tendsto (fun t => gaussianAεPointwiseIntegrand n f ε t x)
          (nhdsWithin 0 (Set.Ioi 0) ⊔ nhdsWithin 0 ({0} : Set ℝ))
          (nhds (gaussianAεPointwiseIntegrand n f ε 0 x)) := by
      exact h_right.sup hsingle
    rw [ContinuousWithinAt, ← nhdsGT_sup_nhdsWithin_singleton]
    exact h_comb
  · have hs_pos : 0 < s := by
      exact lt_of_le_of_ne hs.1 (Ne.symm hs0)
    let g : Gaussian.GaussianSpaceEuc n → ℝ := fun y => f y.ofLp
    have hf_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ y, ‖f y‖ ≤ C * (1 + ‖y‖ ^ m) := by
      refine ⟨1, 0, by norm_num, by norm_num, fun y => ?_⟩
      have hy := hsmooth.range y
      have hnorm : ‖f y‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg hy.1]
        linarith
      have hpow : ‖y‖ ^ (0 : ℝ) = 1 := by
        simp
      rw [hpow]
      nlinarith
    have hPt_c2_coord : ContDiff ℝ 2 (ornsteinUhlenbeck' n s f) :=
      ornsteinUhlenbeck'_contDiff f s hsmooth.smooth hf_growth hsmooth.grad_growth
        hsmooth.hess_growth
    have h_ofLp : ContDiff ℝ 2 (WithLp.ofLp (p := 2) (V := Fin n → ℝ)) :=
      PiLp.contDiff_ofLp
    have hPt_c2 : ContDiff ℝ 2 (Gaussian.ornsteinUhlenbeckEuc n s g) := by
      have hPt_fun :
          Gaussian.ornsteinUhlenbeckEuc n s g =
            (ornsteinUhlenbeck' n s f) ∘
              (WithLp.ofLp (p := 2) (V := Fin n → ℝ)) := by
        funext y
        simp [g, Gaussian.ornsteinUhlenbeckEuc]
      rw [hPt_fun]
      exact hPt_c2_coord.comp h_ofLp
    have hsem :
        HasDerivAt (fun t => Gaussian.ornsteinUhlenbeckEuc n t g x)
          (Gaussian.ouGeneratorEuc (Gaussian.ornsteinUhlenbeckEuc n s g) x) s :=
      Gaussian.ornsteinUhlenbeckEuc_hasDerivAt g
        (gaussianInputEuc_range_of_smoothInput hsmooth)
        (gaussianInputEuc_smooth_of_smoothInput hsmooth)
        (gaussianInputEuc_grad_growth_of_smoothInput hsmooth)
        (gaussianInputEuc_hess_growth_of_smoothInput hsmooth)
        (gaussianInputEuc_third_growth_of_smoothInput hsmooth)
        s hs_pos x
    have hu_contAt : ContinuousAt (fun t => gaussianUεEuc n f ε t x) s := by
      have hu' :
          HasDerivAt (fun t => gaussianUεEuc n f ε t x)
            (Gaussian.ouGeneratorEuc (gaussianUεEuc n f ε s) x) s := by
        have hfun :
            (fun t => gaussianUεEuc n f ε t x) =
              fun t => Gaussian.ornsteinUhlenbeckEuc n t g x + ε := by
          funext t
          simp [g, gaussianUεEuc, gaussianUε, Gaussian.ornsteinUhlenbeckEuc]
        rw [hfun]
        have hgen :
            Gaussian.ouGeneratorEuc (gaussianUεEuc n f ε s) x =
              Gaussian.ouGeneratorEuc (Gaussian.ornsteinUhlenbeckEuc n s g) x := by
          change
            Gaussian.ouGeneratorEuc (fun y => Gaussian.ornsteinUhlenbeckEuc n s g y + ε) x =
              Gaussian.ouGeneratorEuc (Gaussian.ornsteinUhlenbeckEuc n s g) x
          exact ouGeneratorEuc_add_const (u := Gaussian.ornsteinUhlenbeckEuc n s g) (c := ε) x hPt_c2
        simpa [hgen] using hsem.add_const ε
      exact hu'.continuousAt
    have hq_contAt : ContinuousAt gaussianGrossQ s := by
      exact
        (continuous_const.add
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousAt
    have hu_pos : 0 < gaussianUεEuc n f ε s x :=
      gaussianUεEuc_pos (n := n) (f := f) (ε := ε) (fun y => (hsmooth.range y).1) hε x
    change ContinuousWithinAt
      (fun t => (gaussianUεEuc n f ε t x) ^ gaussianGrossQ t)
      (Set.Icc (0 : ℝ) T) s
    simpa using
      (hu_contAt.continuousWithinAt.rpow hq_contAt.continuousWithinAt (Or.inl hu_pos.ne'))

/-- For `T > 0`, `A_ε` is continuous on `[0, T]` for every smooth input `f` and `ε > 0`. -/
theorem mooGaussianGrossNelsonSmoothAContinuousOn_theorem (hT : 0 < T) :
    MooGaussianGrossNelsonSmoothAContinuousOn T :=
  mooGaussianGrossNelsonSmoothAContinuousOn_of_pointwiseContinuousOn
    (mooGaussianGrossNelsonSmoothPointwiseAContinuousOn_theorem hT)

/-- For `T > 0`, `Φ_ε` is continuous on `[0, T]` for every smooth input `f` and `ε > 0`. -/
theorem mooGaussianGrossNelsonSmoothContinuousOn_theorem (hT : 0 < T) :
    MooGaussianGrossNelsonSmoothContinuousOn T :=
  mooGaussianGrossNelsonSmoothContinuousOn_of_AContinuousOn
    (mooGaussianGrossNelsonSmoothAContinuousOn_theorem hT)

/-- Assuming `GaussianEuclideanLogSobolevSq`, the regularized estimate
`‖U_{1/√2} f + ε‖₃ ≤ ‖f + ε‖₂` holds for every smooth input `f` and `ε > 0`. -/
theorem mooGaussianOUHypercontractiveSqrtTwoNonnegEps_smooth_of_euclideanLogSobolevSq
    (hls : GaussianEuclideanLogSobolevSq) :
    ∀ {n : ℕ} (f : (Fin n → ℝ) → ℝ) (ε : ℝ),
      MooGaussianAεSmoothInput n f →
      0 < ε →
      (Gaussian.gaussianMean n
          (fun z => (gaussianNoiseOp n (1 / Real.sqrt 2) f z + ε) ^ (3 : ℝ))) ^ (1 / 3 : ℝ) ≤
        (Gaussian.gaussianMean n (fun z => (f z + ε) ^ (2 : ℝ))) ^ (1 / 2 : ℝ) := by
  exact
    mooGaussianOUHypercontractiveSqrtTwoNonnegEps_smooth_of_euclideanLogSobolevSq_of_continuousOn
      hls (mooGaussianGrossNelsonSmoothContinuousOn_theorem log_sqrt_two_pos)

end

end Gaussian
