import Gaussian.Hypercontractivity.Aeps.AnalyticReduction
import Gaussian.Hypercontractivity.Gross.DerivativeReduction
import Gaussian.BakryLedoux.ChainRule
import Gaussian.Isoperimetry.Bobkov.GeneratorCommutation
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Pointwise chain rule for the `A_ε` integrand

This file proves the pointwise chain rule for the regularized orbit `u_t = P_t f + ε` of a smooth
input:

`d/dt (u_t(x) ^ q(t)) = q'(t) u_t(x)^q log u_t(x) + q(t) u_t(x)^(q-1) L u_t(x)`

(`mooGaussianAεSmoothPointwiseDerivativeStep_theorem`), and states the remaining input for the
raw derivative formula, differentiation under the integral sign
(`MooGaussianAεSmoothDifferentiationUnderIntegral`).
-/

namespace Gaussian

open MeasureTheory Gaussian Gaussian

noncomputable section

variable {T : ℝ}

lemma gaussianInputEuc_range_of_smoothInput
    {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hsmooth : MooGaussianAεSmoothInput n f) :
    ∀ x : Gaussian.GaussianSpaceEuc n, 0 ≤ f x.ofLp ∧ f x.ofLp ≤ 1 := by
  intro x
  simpa using hsmooth.range x.ofLp

lemma gaussianInputEuc_smooth_of_smoothInput
    {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hsmooth : MooGaussianAεSmoothInput n f) :
    ContDiff ℝ 3 (fun x : Gaussian.GaussianSpaceEuc n => f x.ofLp) := by
  simpa [Function.comp_def] using hsmooth.smooth.comp PiLp.contDiff_ofLp

lemma gaussianInputEuc_grad_growth_of_smoothInput
    {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hsmooth : MooGaussianAεSmoothInput n f) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i : Fin n, ∀ y : Gaussian.GaussianSpaceEuc n,
        ‖Gaussian.eGrad (fun x : Gaussian.GaussianSpaceEuc n => f x.ofLp) y i‖ ≤
        C * (1 + ‖y.ofLp‖ ^ m) := by
  rcases hsmooth.grad_growth with ⟨C, m, hC, hm, hgrad⟩
  refine ⟨C, m, hC, hm, ?_⟩
  intro i y
  simpa [Gaussian.eGrad] using hgrad i y.ofLp

lemma gaussianInputEuc_hess_growth_of_smoothInput
    {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hsmooth : MooGaussianAεSmoothInput n f) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j : Fin n, ∀ y : Gaussian.GaussianSpaceEuc n,
        ‖Gaussian.eGrad (fun z => Gaussian.eGrad (fun x : Gaussian.GaussianSpaceEuc n => f x.ofLp) z i) y j‖ ≤
          C * (1 + ‖y.ofLp‖ ^ m) := by
  rcases hsmooth.hess_growth with ⟨C, m, hC, hm, hhess⟩
  refine ⟨C, m, hC, hm, ?_⟩
  intro i j y
  simpa [Gaussian.eGrad] using hhess i j y.ofLp

lemma gaussianInputEuc_third_growth_of_smoothInput
    {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hsmooth : MooGaussianAεSmoothInput n f) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k : Fin n, ∀ y : Gaussian.GaussianSpaceEuc n,
        ‖Gaussian.eGrad
            (fun z => Gaussian.eGrad (fun w => Gaussian.eGrad (fun x : Gaussian.GaussianSpaceEuc n => f x.ofLp) w i) z j)
            y k‖ ≤
          C * (1 + ‖y.ofLp‖ ^ m) := by
  rcases hsmooth.third_growth with ⟨C, m, hC, hm, hthird⟩
  refine ⟨C, m, hC, hm, ?_⟩
  intro i j k y
  simpa [Gaussian.eGrad] using hthird i j k y.ofLp

lemma ouGeneratorEuc_add_const
    {n : ℕ} (u : Gaussian.GaussianSpaceEuc n → ℝ) (c : ℝ) (x : Gaussian.GaussianSpaceEuc n)
    (hu : ContDiff ℝ 2 u) :
    Gaussian.ouGeneratorEuc (fun y => u y + c) x = Gaussian.ouGeneratorEuc u x := by
  have hΦ : ContDiff ℝ 2 (fun y : ℝ => y + c) := by simpa using contDiff_id.add contDiff_const
  have hcomp : (fun y : Gaussian.GaussianSpaceEuc n => u y + c) = fun y => ((fun z : ℝ => z + c) ∘ u) y := by
    funext y
    simp
  rw [hcomp, Gaussian.ouGeneratorEuc_comp (Φ := fun y : ℝ => y + c) (v := u) hΦ hu x]
  have hiter : iteratedDeriv 2 (fun y : ℝ => y + c) (u x) = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    simp
  simp [hiter]

/-- The pointwise chain rule: for every smooth input `f`, `ε > 0`, `t ∈ (0, T)` and `x`, the map
`s ↦ u_s(x)^{q(s)}` has derivative `q'(t) u^q log u + q(t) u^(q-1) L u` at `t`, evaluated at
`x`, where `u = P_t f + ε`. -/
def MooGaussianAεSmoothPointwiseDerivativeStep (T : ℝ) : Prop :=
  ∀ {n : ℕ} (f : (Fin n → ℝ) → ℝ) (ε : ℝ),
    MooGaussianAεSmoothInput n f →
    0 < ε →
    ∀ t ∈ Set.Ioo (0 : ℝ) T,
      ∀ x : Gaussian.GaussianSpaceEuc n,
        ∃ d,
          HasDerivAt
            (fun s => (gaussianUεEuc n f ε s x) ^ gaussianGrossQ s)
            d t ∧
          d =
            deriv gaussianGrossQ t *
              (gaussianUεEuc n f ε t x) ^ gaussianGrossQ t *
              Real.log (gaussianUεEuc n f ε t x) +
            gaussianGrossQ t *
              (gaussianUεEuc n f ε t x) ^ (gaussianGrossQ t - 1) *
              Gaussian.ouGeneratorEuc (gaussianUεEuc n f ε t) x

theorem mooGaussianAεSmoothPointwiseDerivativeStep_theorem :
    MooGaussianAεSmoothPointwiseDerivativeStep T := by
  intro n f ε hsmooth hε t ht x
  let g : Gaussian.GaussianSpaceEuc n → ℝ := fun y => f y.ofLp
  have hf_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ y, ‖f y‖ ≤ C * (1 + ‖y‖ ^ m) := by
    refine ⟨1, 0, by norm_num, by norm_num, fun y => ?_⟩
    have hy := hsmooth.range y
    have hnorm : ‖f y‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg hy.1]
      linarith
    have hpow : ‖y‖ ^ (0 : ℝ) = 1 := by simp
    rw [hpow]
    nlinarith
  have hPt_c2_coord : ContDiff ℝ 2 (ornsteinUhlenbeck' n t f) := by
    exact ornsteinUhlenbeck'_contDiff f t hsmooth.smooth hf_growth hsmooth.grad_growth
      hsmooth.hess_growth
  have h_ofLp : ContDiff ℝ 2 (WithLp.ofLp (p := 2) (V := Fin n → ℝ)) :=
    PiLp.contDiff_ofLp
  have hPt_c2 : ContDiff ℝ 2 (Gaussian.ornsteinUhlenbeckEuc n t g) := by
    change ContDiff ℝ 2 ((ornsteinUhlenbeck' n t f) ∘ WithLp.ofLp)
    exact hPt_c2_coord.comp h_ofLp
  have hsem :
      HasDerivAt (fun s => Gaussian.ornsteinUhlenbeckEuc n s g x)
        (Gaussian.ouGeneratorEuc (Gaussian.ornsteinUhlenbeckEuc n t g) x) t :=
    Gaussian.ornsteinUhlenbeckEuc_hasDerivAt g
      (gaussianInputEuc_range_of_smoothInput hsmooth)
      (gaussianInputEuc_smooth_of_smoothInput hsmooth)
      (gaussianInputEuc_grad_growth_of_smoothInput hsmooth)
      (gaussianInputEuc_hess_growth_of_smoothInput hsmooth)
      (gaussianInputEuc_third_growth_of_smoothInput hsmooth)
      t ht.1 x
  have hu' :
      HasDerivAt (fun s => gaussianUεEuc n f ε s x)
        (Gaussian.ouGeneratorEuc (gaussianUεEuc n f ε t) x) t := by
    have hgen :=
      ouGeneratorEuc_add_const (u := Gaussian.ornsteinUhlenbeckEuc n t g) (c := ε) x hPt_c2
    change HasDerivAt (fun s => Gaussian.ornsteinUhlenbeckEuc n s g x + ε)
      (Gaussian.ouGeneratorEuc (fun y => Gaussian.ornsteinUhlenbeckEuc n t g y + ε) x) t
    rw [hgen]
    exact hsem.add_const ε
  have hu_pos : 0 < gaussianUεEuc n f ε t x :=
    gaussianUεEuc_pos (n := n) (f := f) (ε := ε) (t := t) (fun y => (hsmooth.range y).1) hε x
  have hpow :
      HasDerivAt
        (fun s => (gaussianUεEuc n f ε s x) ^ gaussianGrossQ s)
        (deriv gaussianGrossQ t *
            (gaussianUεEuc n f ε t x) ^ gaussianGrossQ t *
            Real.log (gaussianUεEuc n f ε t x) +
          gaussianGrossQ t *
            (gaussianUεEuc n f ε t x) ^ (gaussianGrossQ t - 1) *
            Gaussian.ouGeneratorEuc (gaussianUεEuc n f ε t) x)
        t := by
    simpa [deriv_gaussianGrossQ, mul_assoc, mul_left_comm, mul_comm,
      add_assoc, add_left_comm, add_comm] using
      hu'.rpow (hasDerivAt_gaussianGrossQ t) hu_pos
  refine ⟨
    deriv gaussianGrossQ t *
        (gaussianUεEuc n f ε t x) ^ gaussianGrossQ t *
        Real.log (gaussianUεEuc n f ε t x) +
      gaussianGrossQ t *
        (gaussianUεEuc n f ε t x) ^ (gaussianGrossQ t - 1) *
        Gaussian.ouGeneratorEuc (gaussianUεEuc n f ε t) x,
    hpow, rfl⟩

/-- Differentiation under the integral: for every smooth input `f`, `ε > 0` and `t ∈ (0, T)`,
`s ↦ ∫ u_s^{q(s)} dγ` has derivative `∫ (q'(t) u^q log u + q(t) u^(q-1) L u) dγ` at `t`, where
`u = P_t f + ε`. Proved as `mooGaussianAεSmoothDifferentiationUnderIntegral_theorem`. -/
def MooGaussianAεSmoothDifferentiationUnderIntegral (T : ℝ) : Prop :=
  ∀ {n : ℕ} (f : (Fin n → ℝ) → ℝ) (ε : ℝ),
    MooGaussianAεSmoothInput n f →
    0 < ε →
    ∀ t ∈ Set.Ioo (0 : ℝ) T,
      HasDerivAt
        (fun s => ∫ x, (gaussianUεEuc n f ε s x) ^ gaussianGrossQ s ∂Gaussian.gaussianMeasureEuc n)
        (∫ x,
          deriv gaussianGrossQ t *
            (gaussianUεEuc n f ε t x) ^ gaussianGrossQ t *
            Real.log (gaussianUεEuc n f ε t x) +
          gaussianGrossQ t *
            (gaussianUεEuc n f ε t x) ^ (gaussianGrossQ t - 1) *
            Gaussian.ouGeneratorEuc (gaussianUεEuc n f ε t) x
          ∂Gaussian.gaussianMeasureEuc n)
        t

end

end Gaussian
