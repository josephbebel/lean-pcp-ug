import Gaussian.Hypercontractivity.Aeps.IntegralClosure
import Gaussian.Hypercontractivity.OU.GrowthCore
import Gaussian.BakryLedoux.Integrability
import Gaussian.BakryLedoux.Growth.Term
import Gaussian.Isoperimetry.Bobkov.Domination
import Gaussian.Calculus.Gradient.Bridge
import Gaussian.OU.Regularization.Main

/-!
# Growth bounds for the regularized orbit

For a smooth input `f` (`MooGaussianAεSmoothInput`) and `t > 0`, this file bounds the regularized
Ornstein–Uhlenbeck orbit `u = P_t f + ε` on Euclidean Gaussian space: `ε ≤ u ≤ 1 + ε`, its
gradient and Hessian grow at most polynomially, and `L u` is integrable for `t ∈ (0, T)`. These
bounds are used to justify the generator-cancellation identity in the Gross argument.
-/

namespace Gaussian

open MeasureTheory Gaussian Gaussian

noncomputable section

variable {T : ℝ}

lemma gaussianUεEuc_range
    {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ε t : ℝ}
    (hsmooth : MooGaussianAεSmoothInput n f) :
    ∀ x : Gaussian.GaussianSpaceEuc n,
      ε ≤ gaussianUεEuc n f ε t x ∧ gaussianUεEuc n f ε t x ≤ 1 + ε := by
  intro x
  have hPt := ornsteinUhlenbeck'_range_01 (n := n) (f := f) (hf := hsmooth.range) t x.ofLp
  constructor
  · dsimp [gaussianUεEuc, gaussianUε]
    linarith
  · dsimp [gaussianUεEuc, gaussianUε]
    linarith

lemma gaussianUεEuc_eGrad_component_growth
    {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ε t : ℝ}
    (hsmooth : MooGaussianAεSmoothInput n f)
    (ht : 0 < t) :
    ∃ C m : ℝ, 1 < C ∧ 0 ≤ m ∧
      ∀ i (x : Gaussian.GaussianSpaceEuc n),
        ‖Gaussian.eGrad (gaussianUεEuc n f ε t) x i‖ ≤ C * (1 + ‖x.ofLp‖ ^ m) := by
  let g : Gaussian.GaussianSpaceEuc n → ℝ := fun y => f y.ofLp
  have hg_range : ∀ y, 0 ≤ g y ∧ g y ≤ 1 := by
    intro y
    exact hsmooth.range y.ofLp
  have hg_smooth : ContDiff ℝ 2 g := by
    simpa [g, Function.comp_def] using
      (hsmooth.smooth.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).comp PiLp.contDiff_ofLp
  rcases hsmooth.grad_growth with ⟨C, m, hC, hm, hgrad⟩
  have hg_grad :
      ∀ i y, ‖Gaussian.eGrad g y i‖ ≤ C * (1 + ‖y.ofLp‖ ^ m) := by
    intro i y
    simpa [g, Gaussian.eGrad] using hgrad i y.ofLp
  obtain ⟨C', hC', hC'bound⟩ :=
    Gaussian.eGrad_ornsteinUhlenbeckEuc_polynomial_growth
      g hg_range hg_smooth t ht C m hC hm hg_grad
  refine ⟨C', m, hC', hm, ?_⟩
  intro i x
  have hu_eq_fun :
      gaussianUεEuc n f ε t = fun y => ε + Gaussian.ornsteinUhlenbeckEuc n t g y := by
    funext y
    simp [gaussianUεEuc, gaussianUε, g, Gaussian.ornsteinUhlenbeckEuc, add_comm]
  have h_eq :
      Gaussian.eGrad (gaussianUεEuc n f ε t) x i =
        Gaussian.eGrad (Gaussian.ornsteinUhlenbeckEuc n t g) x i := by
    rw [hu_eq_fun]
    change deriv
        (fun s =>
          ε +
            ((Gaussian.ornsteinUhlenbeckEuc n t g) ∘
              fun r => WithLp.toLp 2 (Function.update x.ofLp i r)) s)
        (x.ofLp i) =
      deriv
        (((Gaussian.ornsteinUhlenbeckEuc n t g) ∘
          fun r => WithLp.toLp 2 (Function.update x.ofLp i r)))
        (x.ofLp i)
    simpa using deriv_const_add (c := ε)
      (f := ((Gaussian.ornsteinUhlenbeckEuc n t g) ∘
        fun r => WithLp.toLp 2 (Function.update x.ofLp i r)))
      (x := x.ofLp i)
  rw [h_eq]
  exact hC'bound i x

lemma gaussianUεEuc_fderiv_polynomial_growth
    {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ε t : ℝ}
    (hsmooth : MooGaussianAεSmoothInput n f)
    (ht : 0 < t) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x : Gaussian.GaussianSpaceEuc n,
        ‖fderiv ℝ (gaussianUεEuc n f ε t) x‖ ≤ C * (1 + ‖x‖ ^ m) := by
  let g : Gaussian.GaussianSpaceEuc n → ℝ := fun y => f y.ofLp
  rcases ornsteinUhlenbeckEuc_fderiv_growth_of_smoothInput_core hsmooth ht with
    ⟨C, m, hC, hm, hbound⟩
  refine ⟨C + 1, m, by positivity, hm, ?_⟩
  intro x
  have hu_eq_fun :
      gaussianUεEuc n f ε t = fun y => ε + Gaussian.ornsteinUhlenbeckEuc n t g y := by
    funext y
    simp [gaussianUεEuc, gaussianUε, g, Gaussian.ornsteinUhlenbeckEuc, add_comm]
  have hdiff :
      DifferentiableAt ℝ (Gaussian.ornsteinUhlenbeckEuc n t g) x := by
    have htwo : ((2 : ℕ∞) : WithTop ℕ∞) ≠ 0 := by
      intro h
      cases h
    exact
      ((ornsteinUhlenbeckEuc_contDiff_two_of_smoothInput_core hsmooth).differentiable
        htwo).differentiableAt
  have hfderiv :
      fderiv ℝ (gaussianUεEuc n f ε t) x =
        fderiv ℝ (Gaussian.ornsteinUhlenbeckEuc n t g) x := by
    rw [hu_eq_fun]
    simp [fderiv_const_add (c := ε) (f := Gaussian.ornsteinUhlenbeckEuc n t g) (x := x)]
  calc
    ‖fderiv ℝ (gaussianUεEuc n f ε t) x‖
        = ‖fderiv ℝ (Gaussian.ornsteinUhlenbeckEuc n t g) x‖ := by rw [hfderiv]
    _ ≤ C * (1 + ‖x‖ ^ m) := hbound x
    _ ≤ (C + 1) * (1 + ‖x‖ ^ m) := by
          have hnonneg : 0 ≤ 1 + ‖x‖ ^ m := by positivity
          nlinarith

lemma gaussianUεEuc_hess_polynomial_growth
    {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ε t : ℝ}
    (hsmooth : MooGaussianAεSmoothInput n f)
    (ht : 0 < t) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x : Gaussian.GaussianSpaceEuc n,
        ‖iteratedFDeriv ℝ 2 (gaussianUεEuc n f ε t) x‖ ≤ C * (1 + ‖x‖ ^ m) := by
  let g : Gaussian.GaussianSpaceEuc n → ℝ := fun y => f y.ofLp
  rcases ornsteinUhlenbeckEuc_hess_growth_of_smoothInput_core hsmooth ht with
    ⟨C, m, hC, hm, hbound⟩
  refine ⟨C + 1, m, by positivity, hm, ?_⟩
  intro x
  have hu2 :
      ContDiff ℝ 2 (Gaussian.ornsteinUhlenbeckEuc n t g) :=
    ornsteinUhlenbeckEuc_contDiff_two_of_smoothInput_core hsmooth
  have hu_eq_fun :
      gaussianUεEuc n f ε t = fun y => ε + Gaussian.ornsteinUhlenbeckEuc n t g y := by
    funext y
    simp [gaussianUεEuc, gaussianUε, g, Gaussian.ornsteinUhlenbeckEuc, add_comm]
  have h_eq :
      iteratedFDeriv ℝ 2 (gaussianUεEuc n f ε t) x =
        iteratedFDeriv ℝ 2 (Gaussian.ornsteinUhlenbeckEuc n t g) x := by
    rw [hu_eq_fun]
    change
      iteratedFDeriv ℝ 2 (((fun _ : Gaussian.GaussianSpaceEuc n => ε) + Gaussian.ornsteinUhlenbeckEuc n t g)) x =
        iteratedFDeriv ℝ 2 (Gaussian.ornsteinUhlenbeckEuc n t g) x
    rw [iteratedFDeriv_add_apply (i := 2) (hf := contDiff_const.contDiffAt) (hg := hu2.contDiffAt)]
    simp [iteratedFDeriv_const_of_ne (by norm_num : (2 : ℕ) ≠ 0)]
  calc
    ‖iteratedFDeriv ℝ 2 (gaussianUεEuc n f ε t) x‖
        = ‖iteratedFDeriv ℝ 2 (Gaussian.ornsteinUhlenbeckEuc n t g) x‖ := by rw [h_eq]
    _ ≤ C * (1 + ‖x‖ ^ m) := hbound x
    _ ≤ (C + 1) * (1 + ‖x‖ ^ m) := by
          have hnonneg : 0 ≤ 1 + ‖x‖ ^ m := by positivity
          nlinarith

lemma gaussianUεEuc_generator_integrable
    {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ε t : ℝ}
    (hsmooth : MooGaussianAεSmoothInput n f)
    (hε : 0 < ε)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    Integrable (fun x => Gaussian.ouGeneratorEuc (gaussianUεEuc n f ε t) x)
      (Gaussian.gaussianMeasureEuc n) := by
  rcases
      mooGaussianAεSmoothLocalGeneratorPolyBound_theorem
        (n := n) f ε hsmooth hε t ht with
    ⟨C, m, hm, hbound⟩
  have hbase :
      Integrable (fun x : Gaussian.GaussianSpaceEuc n => C * (1 + ‖x.ofLp‖ ^ m))
        (Gaussian.gaussianMeasureEuc n) := by
    simpa [mul_add] using
      (Gaussian.integrable_one_add_norm_ofLp_rpow_gaussianMeasureEuc (n := n) hm).const_mul C
  have hmeas :
      AEStronglyMeasurable
        (fun x => Gaussian.ouGeneratorEuc (gaussianUεEuc n f ε t) x) (Gaussian.gaussianMeasureEuc n) := by
    have hu2 : ContDiff ℝ 2 (gaussianUεEuc n f ε t) :=
      gaussianUεEuc_contDiff_two_of_smoothInput hsmooth
    have hcont : Continuous (fun x => Gaussian.ouGeneratorEuc (gaussianUεEuc n f ε t) x) := by
      simpa using
        (Gaussian.ouGeneratorEuc_contDiff (n := n) (k := (0 : ℕ∞))
          (gaussianUεEuc n f ε t) (by simpa using hu2)).continuous
    exact hcont.aestronglyMeasurable
  refine hbase.mono' hmeas ?_
  refine ae_of_all _ ?_
  intro x
  have h0 : t ∈ Metric.ball t (gaussianGrossLocalRadius T t) := by
    exact Metric.mem_ball_self (gaussianGrossLocalRadius_pos ht)
  calc
    ‖Gaussian.ouGeneratorEuc (gaussianUεEuc n f ε t) x‖
        = |Gaussian.ouGeneratorEuc (gaussianUεEuc n f ε t) x| := by rw [Real.norm_eq_abs]
    _ ≤ C * (1 + ‖x.ofLp‖ ^ m) := hbound x t h0


end

end Gaussian
