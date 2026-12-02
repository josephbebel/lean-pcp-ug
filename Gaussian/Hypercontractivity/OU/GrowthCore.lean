import Gaussian.Hypercontractivity.Aeps.PointwiseDerivative
import Gaussian.BakryLedoux.Growth.Term
import Gaussian.OU.ContDiff
import Gaussian.OU.Range
import Gaussian.BakryLedoux.CoefficientPointwise
import Gaussian.BakryLedoux.CoefficientIntegrated
import Gaussian.BakryLedoux.CoefficientRegularity
import Gaussian.BakryLedoux.Growth.EHessOU
import Gaussian.Isoperimetry.Euclidean.OU
import Gaussian.Isoperimetry.Euclidean.OUContinuity

/-!
# Growth bounds for the smoothed input

For a smooth input `f` (`MooGaussianAεSmoothInput`) transported to Euclidean Gaussian space,
`f` and, for `t > 0`, the first and second derivatives of `P_t f` grow at most polynomially, and
`P_t f` is of class `C²`. These bounds are the hypotheses of the differentiation and
integration-by-parts lemmas for the Ornstein–Uhlenbeck semigroup.
-/

namespace Gaussian

open MeasureTheory Gaussian

noncomputable section

/-- A smooth input grows at most polynomially: `|f x| ≤ C (1 + ‖x‖^m)`. -/
lemma gaussianInputEuc_value_growth_of_smoothInput_core
    {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hsmooth : MooGaussianAεSmoothInput n f) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x : Gaussian.GaussianSpaceEuc n, ‖f x.ofLp‖ ≤ C * (1 + ‖x‖ ^ m) := by
  refine ⟨1, 0, by norm_num, by norm_num, ?_⟩
  intro x
  have hx := hsmooth.range x.ofLp
  rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
  simp
  linarith

/-- For a smooth input `f`, `P_t f` is of class `C²` on Euclidean Gaussian space. -/
lemma ornsteinUhlenbeckEuc_contDiff_two_of_smoothInput_core
    {n : ℕ} {f : (Fin n → ℝ) → ℝ} {t : ℝ}
    (hsmooth : MooGaussianAεSmoothInput n f) :
    ContDiff ℝ 2 (Gaussian.ornsteinUhlenbeckEuc n t (fun x : Gaussian.GaussianSpaceEuc n => f x.ofLp)) := by
  let g : Gaussian.GaussianSpaceEuc n → ℝ := fun x => f x.ofLp
  let gCoord : (Fin n → ℝ) → ℝ := f
  have hgrowth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ y, ‖gCoord y‖ ≤ C * (1 + ‖y‖ ^ m) := by
    refine ⟨1, 0, by norm_num, by norm_num, ?_⟩
    intro y
    have hy := hsmooth.range y
    rw [Real.norm_eq_abs, abs_of_nonneg hy.1]
    simp
    linarith
  have hcoord : ContDiff ℝ 2 (ornsteinUhlenbeck' n t gCoord) :=
    ornsteinUhlenbeck'_contDiff gCoord t hsmooth.smooth hgrowth hsmooth.grad_growth hsmooth.hess_growth
  change ContDiff ℝ 2 (ornsteinUhlenbeck' n t f ∘ WithLp.ofLp)
  simpa [gCoord] using hcoord.comp PiLp.contDiff_ofLp

/-- For a smooth input `f` and `t > 0`, `‖D(P_t f)(x)‖ ≤ C (1 + ‖x‖^m)`. -/
lemma ornsteinUhlenbeckEuc_fderiv_growth_of_smoothInput_core
    {n : ℕ} {f : (Fin n → ℝ) → ℝ} {t : ℝ}
    (hsmooth : MooGaussianAεSmoothInput n f) (ht : 0 < t) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x : Gaussian.GaussianSpaceEuc n,
        ‖fderiv ℝ (Gaussian.ornsteinUhlenbeckEuc n t (fun y : Gaussian.GaussianSpaceEuc n => f y.ofLp)) x‖ ≤
          C * (1 + ‖x‖ ^ m) := by
  let u : Gaussian.GaussianSpaceEuc n → ℝ :=
    Gaussian.ornsteinUhlenbeckEuc n t (fun y : Gaussian.GaussianSpaceEuc n => f y.ofLp)
  have hsmooth2 : ContDiff ℝ 2 (fun y : Gaussian.GaussianSpaceEuc n => f y.ofLp) :=
    (gaussianInputEuc_smooth_of_smoothInput hsmooth).of_le (by norm_num)
  obtain ⟨Cg, mg, hCg, hmg, hgradEuc⟩ :=
    gaussianInputEuc_grad_growth_of_smoothInput hsmooth
  obtain ⟨Cu, hCu_gt_one, hu_egrad_bd⟩ :=
    Gaussian.eGrad_ornsteinUhlenbeckEuc_polynomial_growth
      (fun y : Gaussian.GaussianSpaceEuc n => f y.ofLp)
      (gaussianInputEuc_range_of_smoothInput hsmooth)
      hsmooth2
      t ht Cg mg hCg hmg hgradEuc
  have hCu_pos : 0 < Cu := lt_trans zero_lt_one hCu_gt_one
  have hu_diff :
      ∀ x : Gaussian.GaussianSpaceEuc n, DifferentiableAt ℝ u x := by
    have htwo : ((2 : ℕ∞) : WithTop ℕ∞) ≠ 0 := by
      intro h
      cases h
    intro x
    exact
      ((ornsteinUhlenbeckEuc_contDiff_two_of_smoothInput_core hsmooth).differentiable htwo).differentiableAt
  have h_egrad_bound : ∀ x k, |Gaussian.eGrad u x k| ≤ Cu * (1 + ‖x‖ ^ mg) := by
    intro x k
    have h := hu_egrad_bd k x
    rw [Real.norm_eq_abs] at h
    calc
      |Gaussian.eGrad u x k| ≤ Cu * (1 + ‖x.ofLp‖ ^ mg) := h
      _ ≤ Cu * (1 + ‖x‖ ^ mg) :=
        Gaussian.polyGrowth_upgrade_ofLp x (le_of_lt hCu_pos) hmg
  exact Gaussian.fderiv_polynomial_growth_of_components u hu_diff Cu mg hCu_pos hmg h_egrad_bound

/-- For a smooth input `f` and `t > 0`, `‖D²(P_t f)(x)‖ ≤ C (1 + ‖x‖^m)`. -/
lemma ornsteinUhlenbeckEuc_hess_growth_of_smoothInput_core
    {n : ℕ} {f : (Fin n → ℝ) → ℝ} {t : ℝ}
    (hsmooth : MooGaussianAεSmoothInput n f) (ht : 0 < t) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x : Gaussian.GaussianSpaceEuc n,
        ‖iteratedFDeriv ℝ 2 (Gaussian.ornsteinUhlenbeckEuc n t (fun y : Gaussian.GaussianSpaceEuc n => f y.ofLp)) x‖ ≤
          C * (1 + ‖x‖ ^ m) := by
  let u : Gaussian.GaussianSpaceEuc n → ℝ :=
    Gaussian.ornsteinUhlenbeckEuc n t (fun y : Gaussian.GaussianSpaceEuc n => f y.ofLp)
  obtain ⟨Ch, mh, hCh, hmh, hhess⟩ := hsmooth.hess_growth
  have hgradEuc :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i (y : Gaussian.GaussianSpaceEuc n),
          ‖Gaussian.eGrad (fun z : Gaussian.GaussianSpaceEuc n => f z.ofLp) y i‖ ≤ C * (1 + ‖y.ofLp‖ ^ m) := by
    exact gaussianInputEuc_grad_growth_of_smoothInput hsmooth
  obtain ⟨C', hC'_pos, hu_hess_bound⟩ :=
    Gaussian.eHess_ornsteinUhlenbeckEuc_polynomial_growth
      (fun y : Gaussian.GaussianSpaceEuc n => f y.ofLp)
      (gaussianInputEuc_range_of_smoothInput hsmooth)
      (gaussianInputEuc_smooth_of_smoothInput hsmooth)
      t ht hgradEuc Ch mh hCh hmh
      (by
        intro i j y
        simpa [Gaussian.eGrad] using hhess i j y.ofLp)
  refine ⟨(n : ℝ) * C' + 1, mh, by positivity, hmh, ?_⟩
  intro x
  have hu_c2 : ContDiff ℝ 2 u := ornsteinUhlenbeckEuc_contDiff_two_of_smoothInput_core hsmooth
  have h_eHess_bound : ∀ i j, |Gaussian.eHess u x i j| ≤ C' * (1 + ‖x.ofLp‖ ^ mh) := by
    intro i j
    calc
      |Gaussian.eHess u x i j| = ‖Gaussian.eGrad (fun z => Gaussian.eGrad u z i) x j‖ := by
        rw [show Gaussian.eGrad (fun z => Gaussian.eGrad u z i) x j = Gaussian.eHess u x i j by rfl]
        rw [Real.norm_eq_abs]
      _ ≤ C' * (1 + ‖x.ofLp‖ ^ mh) := hu_hess_bound i j x
  calc
    ‖iteratedFDeriv ℝ 2 u x‖
        ≤ n * (C' * (1 + ‖x.ofLp‖ ^ mh)) :=
          Gaussian.iteratedFDeriv_2_le_n_mul_max_eHess u hu_c2 x
            (C' * (1 + ‖x.ofLp‖ ^ mh)) (by positivity) h_eHess_bound
    _ ≤ n * (C' * (1 + ‖x‖ ^ mh)) := by
          have hup : C' * (1 + ‖x.ofLp‖ ^ mh) ≤ C' * (1 + ‖x‖ ^ mh) :=
            Gaussian.polyGrowth_upgrade_ofLp x (le_of_lt hC'_pos) hmh
          have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          nlinarith
    _ = (n : ℝ) * C' * (1 + ‖x‖ ^ mh) := by ring
    _ ≤ ((n : ℝ) * C' + 1) * (1 + ‖x‖ ^ mh) := by
          have hnonneg : 0 ≤ 1 + ‖x‖ ^ mh := by positivity
          nlinarith

end

end Gaussian
