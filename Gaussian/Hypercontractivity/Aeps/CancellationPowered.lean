import Gaussian.Hypercontractivity.Aeps.CancellationClosure
import Gaussian.Hypercontractivity.RpowBounds
import Gaussian.OU.Regularization.Main
import Gaussian.Isoperimetry.Euclidean.EGradIterates
import Gaussian.BakryLedoux.WeightedQuantile
import Gaussian.BakryLedoux.Leibniz
import Gaussian.Calculus.Gradient.Bridge

/-!
# Generator cancellation for the smooth `A_ε` step

This file proves `MooGaussianAεSmoothGeneratorCancellationStep`: for a smooth input `f`, `ε > 0`
and `t ∈ (0, T)`, the regularized orbit `u = P_t f + ε` and `q = q(t)` satisfy
`∫ u^(q-1) L u dγ = -(q-1) ∫ u^(q-2) Γ(u) dγ`. The work is to verify the hypotheses of the
cancellation identity (`MooGaussianAεSmoothGeneratorCancellationInput`): `u^q` and its first
two derivatives grow at most polynomially (via the power chain rule, after normalizing `u` by
`1 + ε` so that it is again a smooth input), and the two integrands are integrable.
-/

namespace Gaussian

open MeasureTheory Gaussian Gaussian
open Gaussian.Regularization
open Gaussian.KernelInterior

noncomputable section

variable {T : ℝ}

lemma mooGaussianAεSmoothInput_affine_local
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
      have hsum :
          gradient' ((fun y => a * g y) + fun _ => b) x i =
            gradient' (fun y => a * g y) x i + gradient' (fun _ => b) x i := by
        simpa using Gaussian.gradient'_add (fun y => a * g y) (fun _ => b) x
          (hg_diff.const_mul a) (differentiableAt_const b) i
      have hsmul :
          gradient' (fun y => a * g y) x i = a * gradient' g x i := by
        have hfun : (a • g) = fun y => a * g y := by
          funext y
          simp [Pi.smul_apply, smul_eq_mul]
        simpa [hfun] using Gaussian.gradient'_const_smul a g x hg_diff i
      have hadd_fun : ((fun y => a * g y) + fun _ => b) = fun y => a * g y + b := by
        funext y
        simp [Pi.add_apply]
      simpa [hadd_fun, hsmul] using hsum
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
        have hsum :
            gradient' ((fun y => a * g y) + fun _ => b) z i =
              gradient' (fun y => a * g y) z i + gradient' (fun _ => b) z i := by
          simpa using Gaussian.gradient'_add (fun y => a * g y) (fun _ => b) z
            (hg_diff.const_mul a) (differentiableAt_const b) i
        have hsmul :
            gradient' (fun y => a * g y) z i = a * gradient' g z i := by
          have hfun : (a • g) = fun y => a * g y := by
            funext y
            simp [Pi.smul_apply, smul_eq_mul]
          simpa [hfun] using Gaussian.gradient'_const_smul a g z hg_diff i
        have hadd_fun : ((fun y => a * g y) + fun _ => b) = fun y => a * g y + b := by
          funext y
          simp [Pi.add_apply]
        simpa [hadd_fun, hsmul] using hsum
      rw [hfun]
      have hsmul_fun :
          (a • fun z => gradient' g z i) = fun z => a * gradient' g z i := by
        funext z
        simp [Pi.smul_apply, smul_eq_mul]
      simpa [hsmul_fun] using
        Gaussian.gradient'_const_smul a (fun z => gradient' g z i) x hgi_diff j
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
        have hgi_diff : DifferentiableAt ℝ (fun y => gradient' g y i) z := by
          have hg_c2 : ContDiff ℝ 2 g := hg.smooth.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
          have hgi_c1 : ContDiff ℝ 1 (fun y => gradient' g y i) :=
            Gaussian.contDiff_one_gradient_component (n := n) (i := i) hg_c2
          exact (hgi_c1.differentiable (by norm_num)).differentiableAt
        have hfun1 :
            (fun u => gradient' (fun y => a * g y + b) u i) =
              fun u => a * gradient' g u i := by
          funext u
          have hg_diff : DifferentiableAt ℝ g u := by
            exact ((hg.smooth.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).differentiable
              (by norm_num : ((1 : ℕ∞) : WithTop ℕ∞) ≠ 0)).differentiableAt
          have hsum :
              gradient' ((fun y => a * g y) + fun _ => b) u i =
                gradient' (fun y => a * g y) u i + gradient' (fun _ => b) u i := by
            simpa using Gaussian.gradient'_add (fun y => a * g y) (fun _ => b) u
              (hg_diff.const_mul a) (differentiableAt_const b) i
          have hsmul :
              gradient' (fun y => a * g y) u i = a * gradient' g u i := by
            have hfun : (a • g) = fun y => a * g y := by
              funext y
              simp [Pi.smul_apply, smul_eq_mul]
            simpa [hfun] using Gaussian.gradient'_const_smul a g u hg_diff i
          have hadd_fun : ((fun y => a * g y) + fun _ => b) = fun y => a * g y + b := by
            funext y
            simp [Pi.add_apply]
          simpa [hadd_fun, hsmul] using hsum
        rw [hfun1]
        have hsmul_fun :
            (a • fun u => gradient' g u i) = fun u => a * gradient' g u i := by
          funext u
          simp [Pi.smul_apply, smul_eq_mul]
        simpa [hsmul_fun] using
          Gaussian.gradient'_const_smul a (fun u => gradient' g u i) z hgi_diff j
      rw [hfun]
      have hsmul_fun :
          (a • fun z => gradient' (gradient' g · i) z j) =
            fun z => a * gradient' (gradient' g · i) z j := by
        funext z
        simp [Pi.smul_apply, smul_eq_mul]
      simpa [hsmul_fun] using
        Gaussian.gradient'_const_smul a (fun z => gradient' (gradient' g · i) z j) x hgij_diff k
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

lemma mooGaussianAεSmoothInput_of_ornsteinUhlenbeck_of_range01_local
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

lemma gaussianUε_normalized_eq_affine
    {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ε t : ℝ}
    (hden_ne : 1 + ε ≠ 0) :
    (fun x => gaussianUε n f ε t x / (1 + ε)) =
      fun x => (1 / (1 + ε)) * ornsteinUhlenbeck' n t f x + ε / (1 + ε) := by
  funext x
  dsimp [gaussianUε]
  field_simp [hden_ne]

lemma gaussianUε_normalized_smoothInput
    {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ε t : ℝ}
    (hsmooth : MooGaussianAεSmoothInput n f)
    (hε : 0 < ε) (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    MooGaussianAεSmoothInput n (fun x => gaussianUε n f ε t x / (1 + ε)) := by
  have hden_pos : 0 < 1 + ε := by linarith
  have hden_ne : 1 + ε ≠ 0 := ne_of_gt hden_pos
  have hou :
      MooGaussianAεSmoothInput n (ornsteinUhlenbeck' n t f) := by
    exact
      mooGaussianAεSmoothInput_of_ornsteinUhlenbeck_of_range01_local
        hsmooth.smooth.continuous.measurable hsmooth.range ht.1
  rw [gaussianUε_normalized_eq_affine (n := n) (f := f) (ε := ε) (t := t) hden_ne]
  refine mooGaussianAεSmoothInput_affine_local hou ?_ ?_ ?_
  · positivity
  · positivity
  · have hsum : (1 + ε)⁻¹ + ε / (1 + ε) = 1 := by
      field_simp [hden_ne]
    simp [hsum]

lemma gaussianUεEuc_pow_fderiv_polynomial_growth
    {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ε t : ℝ}
    (hsmooth : MooGaussianAεSmoothInput n f)
    (hε : 0 < ε) (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    let u := gaussianUεEuc n f ε t
    let q := gaussianGrossQ t
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x : Gaussian.GaussianSpaceEuc n, ‖fderiv ℝ (fun y => u y ^ q) x‖ ≤ C * (1 + ‖x‖ ^ m) := by
  let u := gaussianUεEuc n f ε t
  let q := gaussianGrossQ t
  let w : (Fin n → ℝ) → ℝ := fun x => gaussianUε n f ε t x / (1 + ε)
  let v : Gaussian.GaussianSpaceEuc n → ℝ := fun x => (w x.ofLp) ^ q
  have hden_pos : 0 < 1 + ε := by linarith
  have hw :
      MooGaussianAεSmoothInput n w :=
    gaussianUε_normalized_smoothInput hsmooth hε ht
  have hw_lower : ∀ x, ε / (1 + ε) ≤ w x := by
    intro x
    have hPt : 0 ≤ ornsteinUhlenbeck' n t f x := ornsteinUhlenbeck'_nonneg (fun y => (hsmooth.range y).1)
    have : ε ≤ ornsteinUhlenbeck' n t f x + ε := by linarith
    dsimp [w, gaussianUε]
    exact (div_le_div_iff_of_pos_right hden_pos).2 this
  let wEuc : Gaussian.GaussianSpaceEuc n → ℝ := fun x => w x.ofLp
  obtain ⟨C, m, hC, hm, hwgrad⟩ := gaussianInputEuc_grad_growth_of_smoothInput hw
  have hw1 : ContDiff ℝ 1 wEuc := (gaussianInputEuc_smooth_of_smoothInput hw).of_le (by norm_num)
  have hΦ1 : ContDiff ℝ 1 (fun y : ℝ => y ^ q) := by
    have hq1 : ((1 : ℕ) : ℝ) ≤ gaussianGrossQ t := by
      exact le_trans (by norm_num) (gaussianGrossQ_two_le_of_mem_Ioo ht)
    simpa [q] using Real.contDiff_rpow_const_of_le (n := 1) hq1
  have hv1 : ContDiff ℝ 1 v := by
    simpa [v, wEuc, Function.comp_def] using (hΦ1.comp hw1)
  have hv_diff : ∀ x : Gaussian.GaussianSpaceEuc n, DifferentiableAt ℝ v x := by
    intro x
    exact (hv1.differentiable (by norm_num : (1 : WithTop ℕ∞) ≠ 0)).differentiableAt
  have hgrad_v :
      ∀ i (x : Gaussian.GaussianSpaceEuc n),
        ‖Gaussian.eGrad v x i‖ ≤ ((|gaussianGrossQ T| + 1) * C) * (1 + ‖x.ofLp‖ ^ m) := by
    intro i x
    have hxrange := hw.range x.ofLp
    have hcoef : |deriv (fun y : ℝ => y ^ q) (w x.ofLp)| ≤ (|gaussianGrossQ T| + 1) := by
      refine le_trans (Gaussian.abs_deriv_rpow_const_le_of_mem_Icc
        hxrange.1 hxrange.2 (by linarith [gaussianGrossQ_two_le_of_mem_Ioo (T := T) ht])) ?_
      have h1 : gaussianGrossQ t ≤ gaussianGrossQ T :=
        gaussianGrossQ_le_endpoint_of_mem_Ioo ht
      have h2 : gaussianGrossQ T ≤ |gaussianGrossQ T| := le_abs_self _
      show gaussianGrossQ t ≤ (|gaussianGrossQ T| + 1)
      linarith
    have hchain :
        Gaussian.eGrad v x i =
          deriv (fun y : ℝ => y ^ q) (wEuc x) * Gaussian.eGrad wEuc x i := by
      have hv_eq : v = (fun y => ((fun z : ℝ => z ^ q) ∘ wEuc) y) := by
        rfl
      rw [hv_eq]
      rw [Gaussian.eGrad_comp_scalar (fun y : ℝ => y ^ q) wEuc hΦ1 hw1 x i]
    calc
      ‖Gaussian.eGrad v x i‖
          = |deriv (fun y : ℝ => y ^ q) (wEuc x)| * ‖Gaussian.eGrad wEuc x i‖ := by
              rw [hchain, norm_mul, Real.norm_eq_abs]
      _ ≤ (|gaussianGrossQ T| + 1) * (C * (1 + ‖x.ofLp‖ ^ m)) := by
            gcongr
            exact hwgrad i x
      _ = ((|gaussianGrossQ T| + 1) * C) * (1 + ‖x.ofLp‖ ^ m) := by ring
  obtain ⟨Cv, mv, hCv, hmv, hv_bound⟩ :=
    Gaussian.fderiv_polynomial_growth_of_components
      v hv_diff ((|gaussianGrossQ T| + 1) * C) m (by positivity) hm (fun x i => by
        calc
          |Gaussian.eGrad v x i|
              = ‖Gaussian.eGrad v x i‖ := by rw [Real.norm_eq_abs]
          _ ≤ ((|gaussianGrossQ T| + 1) * C) * (1 + ‖x.ofLp‖ ^ m) := hgrad_v i x
          _ ≤ ((|gaussianGrossQ T| + 1) * C) * (1 + ‖x‖ ^ m) := Gaussian.polyGrowth_upgrade_ofLp x (by positivity) hm)
  have hu_eq :
      ∀ x : Gaussian.GaussianSpaceEuc n, u x = (1 + ε) * w x.ofLp := by
    intro x
    dsimp [u, w, gaussianUεEuc, gaussianUε]
    field_simp [ne_of_gt hden_pos]
  have hpow_eq :
      (fun y : Gaussian.GaussianSpaceEuc n => u y ^ q) = fun y => (1 + ε) ^ q * v y := by
    funext y
    have hw_nonneg : 0 ≤ w y.ofLp := (hw.range _).1
    rw [hu_eq y, Real.mul_rpow (by positivity) hw_nonneg]
  refine ⟨(1 + ε) ^ q * Cv + 1, mv, by positivity, hmv, ?_⟩
  intro x
  calc
    ‖fderiv ℝ (fun y : Gaussian.GaussianSpaceEuc n => u y ^ q) x‖
        = ‖fderiv ℝ (fun y : Gaussian.GaussianSpaceEuc n => (1 + ε) ^ q * v y) x‖ := by
            rw [hpow_eq]
    _ = ‖(1 + ε) ^ q • fderiv ℝ v x‖ := by
          rw [fderiv_const_mul (hv_diff x)]
    _ = (1 + ε) ^ q * ‖fderiv ℝ v x‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg]
          exact Real.rpow_nonneg (by positivity) q
    _ ≤ (1 + ε) ^ q * (Cv * (1 + ‖x‖ ^ mv)) := by
          gcongr
          exact hv_bound x
    _ ≤ ((1 + ε) ^ q * Cv + 1) * (1 + ‖x‖ ^ mv) := by
          have hnonneg : 0 ≤ 1 + ‖x‖ ^ mv := by positivity
          nlinarith

lemma gaussianUεEuc_pow_hess_component_bound_at
    {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ε t : ℝ}
    (hsmooth : MooGaussianAεSmoothInput n f)
    (hε : 0 < ε) (ht : t ∈ Set.Ioo (0 : ℝ) T)
    {Cg mg Ch mh : ℝ}
    (hCg : 0 < Cg) (hmg : 0 ≤ mg)
    (hwgrad :
      ∀ (i : Fin n) (y : Gaussian.GaussianSpaceEuc n),
        ‖Gaussian.eGrad (fun z : Gaussian.GaussianSpaceEuc n => gaussianUε n f ε t z.ofLp / (1 + ε)) y i‖ ≤
          Cg * (1 + ‖y.ofLp‖ ^ mg))
    (hCh : 0 < Ch) (hmh : 0 ≤ mh)
    (hwhess :
      ∀ (i j : Fin n) (y : Gaussian.GaussianSpaceEuc n),
        ‖Gaussian.eGrad
            (fun z => Gaussian.eGrad (fun x : Gaussian.GaussianSpaceEuc n => gaussianUε n f ε t x.ofLp / (1 + ε)) z i) y j‖
          ≤ Ch * (1 + ‖y.ofLp‖ ^ mh))
    (x : Gaussian.GaussianSpaceEuc n) (i j : Fin n) :
    |Gaussian.eHess
        (fun y : Gaussian.GaussianSpaceEuc n =>
          (gaussianUε n f ε t y.ofLp / (1 + ε)) ^ gaussianGrossQ t) x i j|
      ≤ (8 * (|gaussianGrossQ T * (gaussianGrossQ T - 1)| + 1) * Cg ^ 2 + 2 * (|gaussianGrossQ T| + 1) * Ch + 1) * (1 + ‖x.ofLp‖ ^ max (2 * mg) mh) := by
  let q := gaussianGrossQ t
  let w : (Fin n → ℝ) → ℝ := fun y => gaussianUε n f ε t y / (1 + ε)
  let wEuc : Gaussian.GaussianSpaceEuc n → ℝ := fun y => w y.ofLp
  let v : Gaussian.GaussianSpaceEuc n → ℝ := fun y => (w y.ofLp) ^ q
  have hw :
      MooGaussianAεSmoothInput n w :=
    gaussianUε_normalized_smoothInput hsmooth hε ht
  have hw2 : ContDiff ℝ 2 wEuc := (gaussianInputEuc_smooth_of_smoothInput hw).of_le (by norm_num)
  have hq2 : ((2 : ℕ) : ℝ) ≤ gaussianGrossQ t := gaussianGrossQ_two_le_of_mem_Ioo ht
  have hΦ2 : ContDiff ℝ 2 (fun y : ℝ => y ^ q) := by
    simpa [q] using Real.contDiff_rpow_const_of_le (n := 2) hq2
  change |Gaussian.eHess v x i j| ≤ (8 * (|gaussianGrossQ T * (gaussianGrossQ T - 1)| + 1) * Cg ^ 2 + 2 * (|gaussianGrossQ T| + 1) * Ch + 1) * (1 + ‖x.ofLp‖ ^ max (2 * mg) mh)
  have hxrange := hw.range x.ofLp
  have hqt2 : (2 : ℝ) ≤ gaussianGrossQ t := gaussianGrossQ_two_le_of_mem_Ioo (T := T) ht
  have hqtT : gaussianGrossQ t ≤ gaussianGrossQ T := gaussianGrossQ_le_endpoint_of_mem_Ioo ht
  have hcoef1 :
      |iteratedDeriv 2 (fun y : ℝ => y ^ q) (w x.ofLp)| ≤ (|gaussianGrossQ T * (gaussianGrossQ T - 1)| + 1) := by
    refine le_trans (by
      simpa [q] using Gaussian.abs_iteratedDeriv_two_rpow_const_le_of_mem_Icc
        hxrange.1 hxrange.2 hqt2) ?_
    have h2 : gaussianGrossQ T * (gaussianGrossQ T - 1) ≤
        |gaussianGrossQ T * (gaussianGrossQ T - 1)| := le_abs_self _
    show gaussianGrossQ t * (gaussianGrossQ t - 1) ≤ (|gaussianGrossQ T * (gaussianGrossQ T - 1)| + 1)
    nlinarith
  have hcoef0 :
      |deriv (fun y : ℝ => y ^ q) (w x.ofLp)| ≤ (|gaussianGrossQ T| + 1) := by
    refine le_trans (Gaussian.abs_deriv_rpow_const_le_of_mem_Icc
      hxrange.1 hxrange.2 (by linarith)) ?_
    have h2 : gaussianGrossQ T ≤ |gaussianGrossQ T| := le_abs_self _
    show gaussianGrossQ t ≤ (|gaussianGrossQ T| + 1)
    linarith
  have hgrad_i : |Gaussian.eGrad wEuc x i| ≤ Cg * (1 + ‖x.ofLp‖ ^ mg) := by
    simpa [Real.norm_eq_abs] using hwgrad i x
  have hgrad_j : |Gaussian.eGrad wEuc x j| ≤ Cg * (1 + ‖x.ofLp‖ ^ mg) := by
    simpa [Real.norm_eq_abs] using hwgrad j x
  have hhess_ij : |Gaussian.eHess wEuc x i j| ≤ Ch * (1 + ‖x.ofLp‖ ^ mh) := by
    have heq :
        Gaussian.eGrad (fun z : Gaussian.GaussianSpaceEuc n => Gaussian.eGrad wEuc z i) x j =
          Gaussian.eHess wEuc x i j := by
      simpa using Gaussian.eGrad_eGrad_eq_eHess (f := wEuc) (x := x) i j
    calc
      |Gaussian.eHess wEuc x i j| =
          ‖Gaussian.eGrad (fun z : Gaussian.GaussianSpaceEuc n => Gaussian.eGrad wEuc z i) x j‖ := by
            rw [← heq, Real.norm_eq_abs]
      _ ≤ Ch * (1 + ‖x.ofLp‖ ^ mh) := by
            simpa [wEuc, w] using hwhess i j x
  have hchain :=
    Gaussian.eHess_comp_scalar (Φ := fun y : ℝ => y ^ q) (v := wEuc) hΦ2 hw2 x i j
  have hv_eq : v = ((fun y : ℝ => y ^ q) ∘ wEuc) := by
    rfl
  rw [hv_eq]
  rw [hchain]
  have hsq :
      |Gaussian.eGrad wEuc x i * Gaussian.eGrad wEuc x j|
        ≤ 4 * Cg ^ 2 * (1 + ‖x.ofLp‖ ^ (2 * mg)) := by
    calc
      |Gaussian.eGrad wEuc x i * Gaussian.eGrad wEuc x j|
          = |Gaussian.eGrad wEuc x i| * |Gaussian.eGrad wEuc x j| := by
            rw [abs_mul]
      _ ≤ (Cg * (1 + ‖x.ofLp‖ ^ mg)) * (Cg * (1 + ‖x.ofLp‖ ^ mg)) := by
            gcongr
      _ = Cg ^ 2 * (1 + ‖x.ofLp‖ ^ mg) ^ (2 : ℕ) := by
            ring
      _ ≤ Cg ^ 2 * (4 * (1 + ‖x.ofLp‖ ^ (2 * mg))) := by
            gcongr
            exact Gaussian.Arithmetic.rpow_growth_sq_le (norm_nonneg x.ofLp) hmg
      _ = 4 * Cg ^ 2 * (1 + ‖x.ofLp‖ ^ (2 * mg)) := by
            ring
  have hpow1 :
      1 + ‖x.ofLp‖ ^ (2 * mg) ≤ 2 * (1 + ‖x.ofLp‖ ^ max (2 * mg) mh) := by
    exact Gaussian.Arithmetic.rpow_growth_exp_mono (norm_nonneg x.ofLp) (by positivity) (le_max_left _ _)
  have hpow2 :
      1 + ‖x.ofLp‖ ^ mh ≤ 2 * (1 + ‖x.ofLp‖ ^ max (2 * mg) mh) := by
    exact Gaussian.Arithmetic.rpow_growth_exp_mono (norm_nonneg x.ofLp) hmh (le_max_right _ _)
  have habs :
      |iteratedDeriv 2 (fun y : ℝ => y ^ q) (wEuc x) * Gaussian.eGrad wEuc x i * Gaussian.eGrad wEuc x j
          + deriv (fun y : ℝ => y ^ q) (wEuc x) * Gaussian.eHess wEuc x i j|
        ≤ (|gaussianGrossQ T * (gaussianGrossQ T - 1)| + 1) * (4 * Cg ^ 2 * (1 + ‖x.ofLp‖ ^ (2 * mg))) + (|gaussianGrossQ T| + 1) * (Ch * (1 + ‖x.ofLp‖ ^ mh)) := by
    have hterm1 :
        |iteratedDeriv 2 (fun y : ℝ => y ^ q) (wEuc x) * Gaussian.eGrad wEuc x i * Gaussian.eGrad wEuc x j|
          ≤ (|gaussianGrossQ T * (gaussianGrossQ T - 1)| + 1) * (4 * Cg ^ 2 * (1 + ‖x.ofLp‖ ^ (2 * mg))) := by
      rw [abs_mul, abs_mul]
      have hsq' :
          |Gaussian.eGrad wEuc x i| * |Gaussian.eGrad wEuc x j|
            ≤ 4 * Cg ^ 2 * (1 + ‖x.ofLp‖ ^ (2 * mg)) := by
        simpa [abs_mul] using hsq
      calc
        |iteratedDeriv 2 (fun y : ℝ => y ^ q) (wEuc x)| * |Gaussian.eGrad wEuc x i| * |Gaussian.eGrad wEuc x j|
            = |iteratedDeriv 2 (fun y : ℝ => y ^ q) (wEuc x)| *
                (|Gaussian.eGrad wEuc x i| * |Gaussian.eGrad wEuc x j|) := by
                ring
        _ ≤ (|gaussianGrossQ T * (gaussianGrossQ T - 1)| + 1) * (|Gaussian.eGrad wEuc x i| * |Gaussian.eGrad wEuc x j|) := by
              exact mul_le_mul_of_nonneg_right hcoef1 (by positivity)
        _ ≤ (|gaussianGrossQ T * (gaussianGrossQ T - 1)| + 1) * (4 * Cg ^ 2 * (1 + ‖x.ofLp‖ ^ (2 * mg))) := by
              gcongr
    have hterm2 :
        |deriv (fun y : ℝ => y ^ q) (wEuc x) * Gaussian.eHess wEuc x i j|
          ≤ (|gaussianGrossQ T| + 1) * (Ch * (1 + ‖x.ofLp‖ ^ mh)) := by
      rw [abs_mul]
      calc
        |deriv (fun y : ℝ => y ^ q) (wEuc x)| * |Gaussian.eHess wEuc x i j|
            ≤ (|gaussianGrossQ T| + 1) * |Gaussian.eHess wEuc x i j| := by
              exact mul_le_mul_of_nonneg_right hcoef0 (abs_nonneg _)
        _ ≤ (|gaussianGrossQ T| + 1) * (Ch * (1 + ‖x.ofLp‖ ^ mh)) := by
              gcongr
    have hadd :
        |iteratedDeriv 2 (fun y : ℝ => y ^ q) (wEuc x) * Gaussian.eGrad wEuc x i * Gaussian.eGrad wEuc x j
            + deriv (fun y : ℝ => y ^ q) (wEuc x) * Gaussian.eHess wEuc x i j|
          ≤ |iteratedDeriv 2 (fun y : ℝ => y ^ q) (wEuc x) * Gaussian.eGrad wEuc x i * Gaussian.eGrad wEuc x j|
            + |deriv (fun y : ℝ => y ^ q) (wEuc x) * Gaussian.eHess wEuc x i j| := by
      exact abs_add_le _ _
    exact hadd.trans (by nlinarith [hterm1, hterm2])
  have hfinal :
      (|gaussianGrossQ T * (gaussianGrossQ T - 1)| + 1) * (4 * Cg ^ 2 * (1 + ‖x.ofLp‖ ^ (2 * mg))) + (|gaussianGrossQ T| + 1) * (Ch * (1 + ‖x.ofLp‖ ^ mh))
        ≤ (8 * (|gaussianGrossQ T * (gaussianGrossQ T - 1)| + 1) * Cg ^ 2 + 2 * (|gaussianGrossQ T| + 1) * Ch + 1) * (1 + ‖x.ofLp‖ ^ max (2 * mg) mh) := by
    have hmain1 :
        (|gaussianGrossQ T * (gaussianGrossQ T - 1)| + 1) * (4 * Cg ^ 2 * (1 + ‖x.ofLp‖ ^ (2 * mg)))
          ≤ 8 * (|gaussianGrossQ T * (gaussianGrossQ T - 1)| + 1) * Cg ^ 2 * (1 + ‖x.ofLp‖ ^ max (2 * mg) mh) := by
      have hc : (0 : ℝ) ≤ (|gaussianGrossQ T * (gaussianGrossQ T - 1)| + 1) * (4 * Cg ^ 2) := by positivity
      calc (|gaussianGrossQ T * (gaussianGrossQ T - 1)| + 1) * (4 * Cg ^ 2 * (1 + ‖x.ofLp‖ ^ (2 * mg)))
          = ((|gaussianGrossQ T * (gaussianGrossQ T - 1)| + 1) * (4 * Cg ^ 2)) * (1 + ‖x.ofLp‖ ^ (2 * mg)) := by ring
        _ ≤ ((|gaussianGrossQ T * (gaussianGrossQ T - 1)| + 1) * (4 * Cg ^ 2)) * (2 * (1 + ‖x.ofLp‖ ^ max (2 * mg) mh)) :=
            mul_le_mul_of_nonneg_left hpow1 hc
        _ = 8 * (|gaussianGrossQ T * (gaussianGrossQ T - 1)| + 1) * Cg ^ 2 * (1 + ‖x.ofLp‖ ^ max (2 * mg) mh) := by ring
    have hmain2 :
        (|gaussianGrossQ T| + 1) * (Ch * (1 + ‖x.ofLp‖ ^ mh))
          ≤ 2 * (|gaussianGrossQ T| + 1) * Ch * (1 + ‖x.ofLp‖ ^ max (2 * mg) mh) := by
      have hc : (0 : ℝ) ≤ (|gaussianGrossQ T| + 1) * Ch := by positivity
      calc (|gaussianGrossQ T| + 1) * (Ch * (1 + ‖x.ofLp‖ ^ mh))
          = ((|gaussianGrossQ T| + 1) * Ch) * (1 + ‖x.ofLp‖ ^ mh) := by ring
        _ ≤ ((|gaussianGrossQ T| + 1) * Ch) * (2 * (1 + ‖x.ofLp‖ ^ max (2 * mg) mh)) :=
            mul_le_mul_of_nonneg_left hpow2 hc
        _ = 2 * (|gaussianGrossQ T| + 1) * Ch * (1 + ‖x.ofLp‖ ^ max (2 * mg) mh) := by ring
    have hnonneg : 0 ≤ 1 + ‖x.ofLp‖ ^ max (2 * mg) mh := by positivity
    have hexpand :
        (8 * (|gaussianGrossQ T * (gaussianGrossQ T - 1)| + 1) * Cg ^ 2 + 2 * (|gaussianGrossQ T| + 1) * Ch + 1) * (1 + ‖x.ofLp‖ ^ max (2 * mg) mh) =
          8 * (|gaussianGrossQ T * (gaussianGrossQ T - 1)| + 1) * Cg ^ 2 * (1 + ‖x.ofLp‖ ^ max (2 * mg) mh) +
            2 * (|gaussianGrossQ T| + 1) * Ch * (1 + ‖x.ofLp‖ ^ max (2 * mg) mh) +
            (1 + ‖x.ofLp‖ ^ max (2 * mg) mh) := by ring
    rw [hexpand]
    linarith
  exact habs.trans hfinal

lemma gaussianUεEuc_pow_hess_polynomial_growth_at
    {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ε t : ℝ}
    (hsmooth : MooGaussianAεSmoothInput n f)
    (hε : 0 < ε) (ht : t ∈ Set.Ioo (0 : ℝ) T)
    {Cg mg Ch mh : ℝ}
    (hCg : 0 < Cg) (hmg : 0 ≤ mg)
    (hwgrad :
      ∀ (i : Fin n) (y : Gaussian.GaussianSpaceEuc n),
        ‖Gaussian.eGrad (fun z : Gaussian.GaussianSpaceEuc n => gaussianUε n f ε t z.ofLp / (1 + ε)) y i‖ ≤
          Cg * (1 + ‖y.ofLp‖ ^ mg))
    (hCh : 0 < Ch) (hmh : 0 ≤ mh)
    (hwhess :
      ∀ (i j : Fin n) (y : Gaussian.GaussianSpaceEuc n),
        ‖Gaussian.eGrad
            (fun z => Gaussian.eGrad (fun x : Gaussian.GaussianSpaceEuc n => gaussianUε n f ε t x.ofLp / (1 + ε)) z i) y j‖
          ≤ Ch * (1 + ‖y.ofLp‖ ^ mh))
    (x : Gaussian.GaussianSpaceEuc n) :
    let u := gaussianUεEuc n f ε t
    let q := gaussianGrossQ t
    ‖iteratedFDeriv ℝ 2 (fun y => u y ^ q) x‖ ≤
      ((1 + ε) ^ q * ((n : ℝ) * (8 * (|gaussianGrossQ T * (gaussianGrossQ T - 1)| + 1) * Cg ^ 2 + 2 * (|gaussianGrossQ T| + 1) * Ch + 1) + 1) + 1) *
        (1 + ‖x‖ ^ max (2 * mg) mh) := by
  let u := gaussianUεEuc n f ε t
  let q := gaussianGrossQ t
  let w : (Fin n → ℝ) → ℝ := fun y => gaussianUε n f ε t y / (1 + ε)
  let v : Gaussian.GaussianSpaceEuc n → ℝ := fun y => (w y.ofLp) ^ q
  have hden_pos : 0 < 1 + ε := by linarith
  have hw :
      MooGaussianAεSmoothInput n w :=
    gaussianUε_normalized_smoothInput hsmooth hε ht
  let wEuc : Gaussian.GaussianSpaceEuc n → ℝ := fun y => w y.ofLp
  have hw2 : ContDiff ℝ 2 wEuc := (gaussianInputEuc_smooth_of_smoothInput hw).of_le (by norm_num)
  have hq2 : ((2 : ℕ) : ℝ) ≤ gaussianGrossQ t := by
    exact gaussianGrossQ_two_le_of_mem_Ioo ht
  have hΦ2 : ContDiff ℝ 2 (fun y : ℝ => y ^ q) := by
    simpa [q] using Real.contDiff_rpow_const_of_le (n := 2) hq2
  have hu_eq :
      ∀ x : Gaussian.GaussianSpaceEuc n, u x = (1 + ε) * w x.ofLp := by
    intro x
    dsimp [u, w, gaussianUεEuc, gaussianUε]
    field_simp [ne_of_gt hden_pos]
  have hpow_eq :
      (fun y : Gaussian.GaussianSpaceEuc n => u y ^ q) = fun y => (1 + ε) ^ q * v y := by
    funext y
    have hw_nonneg : 0 ≤ w y.ofLp := (hw.range _).1
    rw [hu_eq y, Real.mul_rpow (by positivity) hw_nonneg]
  have h_comp :=
    fun i j =>
      gaussianUεEuc_pow_hess_component_bound_at
        hsmooth hε ht hCg hmg hwgrad hCh hmh hwhess x i j
  have hbase_v :
      ‖iteratedFDeriv ℝ 2 v x‖ ≤
        (n : ℝ) * ((8 * (|gaussianGrossQ T * (gaussianGrossQ T - 1)| + 1) * Cg ^ 2 + 2 * (|gaussianGrossQ T| + 1) * Ch + 1) * (1 + ‖x.ofLp‖ ^ max (2 * mg) mh)) := by
    have hCnonneg :
        0 ≤ (8 * (|gaussianGrossQ T * (gaussianGrossQ T - 1)| + 1) * Cg ^ 2 + 2 * (|gaussianGrossQ T| + 1) * Ch + 1) * (1 + ‖x.ofLp‖ ^ max (2 * mg) mh) := by positivity
    simpa using
      Gaussian.iteratedFDeriv_2_le_n_mul_max_eHess
        (n := n) v (by simpa [v, wEuc, Function.comp_def] using (hΦ2.comp hw2)) x
        ((8 * (|gaussianGrossQ T * (gaussianGrossQ T - 1)| + 1) * Cg ^ 2 + 2 * (|gaussianGrossQ T| + 1) * Ch + 1) * (1 + ‖x.ofLp‖ ^ max (2 * mg) mh)) hCnonneg h_comp
  have hscaled :
      iteratedFDeriv ℝ 2 (fun y : Gaussian.GaussianSpaceEuc n => u y ^ q) x =
        (1 + ε) ^ q • iteratedFDeriv ℝ 2 v x := by
    rw [hpow_eq]
    have hv2 : ContDiff ℝ 2 v := by
      simpa [v, wEuc, Function.comp_def] using (hΦ2.comp hw2)
    have hv_at : ContDiffAt ℝ 2 v x := hv2.contDiffAt
    simpa [smul_eq_mul] using
      (iteratedFDeriv_const_smul_apply' (a := (1 + ε) ^ q) (i := 2) (f := v) (x := x) hv_at)
  calc
    ‖iteratedFDeriv ℝ 2 (fun y : Gaussian.GaussianSpaceEuc n => u y ^ q) x‖
        = ‖(1 + ε) ^ q • iteratedFDeriv ℝ 2 v x‖ := by
          rw [hscaled]
    _ = (1 + ε) ^ q * ‖iteratedFDeriv ℝ 2 v x‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg]
          exact Real.rpow_nonneg (by positivity) q
    _ ≤ (1 + ε) ^ q *
        ((n : ℝ) * ((8 * (|gaussianGrossQ T * (gaussianGrossQ T - 1)| + 1) * Cg ^ 2 + 2 * (|gaussianGrossQ T| + 1) * Ch + 1) * (1 + ‖x.ofLp‖ ^ max (2 * mg) mh))) := by
          gcongr
    _ ≤ (1 + ε) ^ q * (((n : ℝ) * (8 * (|gaussianGrossQ T * (gaussianGrossQ T - 1)| + 1) * Cg ^ 2 + 2 * (|gaussianGrossQ T| + 1) * Ch + 1) + 1) *
        (1 + ‖x‖ ^ max (2 * mg) mh)) := by
          apply mul_le_mul_of_nonneg_left
          · have hup :
                1 * (1 + ‖x.ofLp‖ ^ max (2 * mg) mh) ≤
                  1 * (1 + ‖x‖ ^ max (2 * mg) mh) := by
                simpa using
                  Gaussian.polyGrowth_upgrade_ofLp x (C := (1 : ℝ)) (m := max (2 * mg) mh)
                    (by positivity) (by positivity)
            have hn_nonneg : 0 ≤ (n : ℝ) := by positivity
            have hcoeff_nonneg : 0 ≤ 8 * (|gaussianGrossQ T * (gaussianGrossQ T - 1)| + 1) * Cg ^ 2 + 2 * (|gaussianGrossQ T| + 1) * Ch + 1 := by positivity
            have hstep1 :
                (n : ℝ) * ((8 * (|gaussianGrossQ T * (gaussianGrossQ T - 1)| + 1) * Cg ^ 2 + 2 * (|gaussianGrossQ T| + 1) * Ch + 1) * (1 + ‖x.ofLp‖ ^ max (2 * mg) mh))
                  ≤ (n : ℝ) * ((8 * (|gaussianGrossQ T * (gaussianGrossQ T - 1)| + 1) * Cg ^ 2 + 2 * (|gaussianGrossQ T| + 1) * Ch + 1) * (1 + ‖x‖ ^ max (2 * mg) mh)) := by
              have hinner :
                  (8 * (|gaussianGrossQ T * (gaussianGrossQ T - 1)| + 1) * Cg ^ 2 + 2 * (|gaussianGrossQ T| + 1) * Ch + 1) * (1 + ‖x.ofLp‖ ^ max (2 * mg) mh)
                    ≤ (8 * (|gaussianGrossQ T * (gaussianGrossQ T - 1)| + 1) * Cg ^ 2 + 2 * (|gaussianGrossQ T| + 1) * Ch + 1) * (1 + ‖x‖ ^ max (2 * mg) mh) := by
                have hup' :
                    1 + ‖x.ofLp‖ ^ max (2 * mg) mh ≤ 1 + ‖x‖ ^ max (2 * mg) mh := by
                  simpa using hup
                exact mul_le_mul_of_nonneg_left hup' hcoeff_nonneg
              exact mul_le_mul_of_nonneg_left hinner hn_nonneg
            have hstep2 :
                (n : ℝ) * ((8 * (|gaussianGrossQ T * (gaussianGrossQ T - 1)| + 1) * Cg ^ 2 + 2 * (|gaussianGrossQ T| + 1) * Ch + 1) * (1 + ‖x‖ ^ max (2 * mg) mh))
                  ≤ (((n : ℝ) * (8 * (|gaussianGrossQ T * (gaussianGrossQ T - 1)| + 1) * Cg ^ 2 + 2 * (|gaussianGrossQ T| + 1) * Ch + 1) + 1) *
                      (1 + ‖x‖ ^ max (2 * mg) mh)) := by
                have hnonneg : 0 ≤ 1 + ‖x‖ ^ max (2 * mg) mh := by positivity
                nlinarith
            exact le_trans hstep1 hstep2
          · exact Real.rpow_nonneg (by positivity) q
    _ ≤ ((1 + ε) ^ q * ((n : ℝ) * (8 * (|gaussianGrossQ T * (gaussianGrossQ T - 1)| + 1) * Cg ^ 2 + 2 * (|gaussianGrossQ T| + 1) * Ch + 1) + 1) + 1) *
        (1 + ‖x‖ ^ max (2 * mg) mh) := by
          have hnonneg : 0 ≤ 1 + ‖x‖ ^ max (2 * mg) mh := by positivity
          nlinarith

lemma gaussianUεEuc_pow_hess_polynomial_growth
    {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ε t : ℝ}
    (hsmooth : MooGaussianAεSmoothInput n f)
    (hε : 0 < ε) (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    let u := gaussianUεEuc n f ε t
    let q := gaussianGrossQ t
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x : Gaussian.GaussianSpaceEuc n, ‖iteratedFDeriv ℝ 2 (fun y => u y ^ q) x‖ ≤ C * (1 + ‖x‖ ^ m) := by
  let hw := gaussianUε_normalized_smoothInput hsmooth hε ht
  obtain ⟨Cg, mg, hCg, hmg, hwgrad⟩ := gaussianInputEuc_grad_growth_of_smoothInput hw
  obtain ⟨Ch, mh, hCh, hmh, hwhess⟩ := gaussianInputEuc_hess_growth_of_smoothInput hw
  let u := gaussianUεEuc n f ε t
  let q := gaussianGrossQ t
  refine ⟨(1 + ε) ^ q * ((n : ℝ) * (8 * (|gaussianGrossQ T * (gaussianGrossQ T - 1)| + 1) * Cg ^ 2 + 2 * (|gaussianGrossQ T| + 1) * Ch + 1) + 1) + 1,
      max (2 * mg) mh, by positivity, by positivity, ?_⟩
  intro x
  simpa [u, q] using
    gaussianUεEuc_pow_hess_polynomial_growth_at hsmooth hε ht hCg hmg hwgrad hCh hmh hwhess x

theorem mooGaussianAεSmoothGeneratorCancellationInput_theorem :
    MooGaussianAεSmoothGeneratorCancellationInput T := by
  intro n f ε hsmooth hε t ht
  dsimp
  constructor
  · exact gaussianUεEuc_contDiff_two_of_smoothInput hsmooth
  constructor
  · refine ⟨(1 + ε) ^ gaussianGrossQ T + 1, 0, by positivity, by norm_num, ?_⟩
    intro x
    have hu_range := gaussianUεEuc_range (ε := ε) (t := t) hsmooth x
    have hu_nonneg : 0 ≤ gaussianUεEuc n f ε t x := le_trans hε.le hu_range.1
    have hq_le : gaussianGrossQ t ≤ gaussianGrossQ T :=
      gaussianGrossQ_le_endpoint_of_mem_Ioo ht
    have hpow_bd :
        (gaussianUεEuc n f ε t x) ^ gaussianGrossQ t ≤ (1 + ε) ^ gaussianGrossQ T := by
      calc
        (gaussianUεEuc n f ε t x) ^ gaussianGrossQ t
            ≤ (1 + ε) ^ gaussianGrossQ t := by
              exact Real.rpow_le_rpow hu_nonneg hu_range.2
                (by linarith [gaussianGrossQ_two_le_of_mem_Ioo ht])
        _ ≤ (1 + ε) ^ gaussianGrossQ T := by
              exact Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1 + ε) hq_le
    have hnonneg :
        0 ≤ (gaussianUεEuc n f ε t x) ^ gaussianGrossQ t := Real.rpow_nonneg hu_nonneg _
    rw [abs_of_nonneg hnonneg]
    calc
      (gaussianUεEuc n f ε t x) ^ gaussianGrossQ t ≤ (1 + ε) ^ gaussianGrossQ T := hpow_bd
      _ ≤ ((1 + ε) ^ gaussianGrossQ T + 1) * (1 + ‖x‖ ^ (0 : ℝ)) := by
          have hx0 : ‖x‖ ^ (0 : ℝ) = 1 := by simp
          rw [hx0]
          nlinarith
  constructor
  · simpa using gaussianUεEuc_pow_fderiv_polynomial_growth hsmooth hε ht
  constructor
  · simpa using gaussianUεEuc_pow_hess_polynomial_growth hsmooth hε ht
  constructor
  · -- Integrability of the generator term follows from the local generator bound.
    let u := gaussianUεEuc n f ε t
    let q := gaussianGrossQ t
    have hLu_int :
        Integrable (fun x => Gaussian.ouGeneratorEuc u x) (Gaussian.gaussianMeasureEuc n) := by
      simpa [u] using gaussianUεEuc_generator_integrable hsmooth hε ht
    have hmeas :
        AEStronglyMeasurable (fun x => q * u x ^ (q - 1))
          (Gaussian.gaussianMeasureEuc n) := by
      have hu2 : ContDiff ℝ 2 u := gaussianUεEuc_contDiff_two_of_smoothInput hsmooth
      have hu_cont : Continuous u := hu2.continuous
      have hpow_cont : Continuous (fun x : Gaussian.GaussianSpaceEuc n => u x ^ (q - 1)) := by
        refine continuous_iff_continuousAt.2 ?_
        intro x
        have hu_pos : 0 < u x := gaussianUεEuc_pos (n := n) (f := f) (ε := ε) (t := t)
          (fun y => (hsmooth.range y).1) hε x
        exact
          (Real.continuousAt_rpow_const (u x) (q - 1) (Or.inl hu_pos.ne')).comp
            hu_cont.continuousAt
      exact (continuous_const.mul hpow_cont).aestronglyMeasurable
    have hfactor_bd :
        ∀ x, ‖q * u x ^ (q - 1)‖ ≤ (|gaussianGrossQ T| + 1) * (1 + ε) ^ (gaussianGrossQ T - 1) := by
      intro x
      have hu_range := gaussianUεEuc_range (ε := ε) (t := t) hsmooth x
      have hu_nonneg : 0 ≤ u x := le_trans hε.le hu_range.1
      have hq_le : q ≤ gaussianGrossQ T := gaussianGrossQ_le_endpoint_of_mem_Ioo ht
      have hpow_bd : u x ^ (q - 1) ≤ (1 + ε) ^ (gaussianGrossQ T - 1) := by
        calc
          u x ^ (q - 1) ≤ (1 + ε) ^ (q - 1) := by
            exact Real.rpow_le_rpow hu_nonneg hu_range.2 (by linarith [gaussianGrossQ_two_le_of_mem_Ioo (T := T) ht])
          _ ≤ (1 + ε) ^ (gaussianGrossQ T - 1) := by
            exact Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1 + ε) (by linarith)
      rw [Real.norm_eq_abs, abs_mul]
      have hq_abs : |q| ≤ (|gaussianGrossQ T| + 1) := by
        rw [abs_of_nonneg]
        · have h2 : gaussianGrossQ T ≤ |gaussianGrossQ T| := le_abs_self _
          show q ≤ (|gaussianGrossQ T| + 1)
          linarith
        · have hq_nonneg : 0 ≤ q := by
            linarith [gaussianGrossQ_two_le_of_mem_Ioo (T := T) ht]
          exact hq_nonneg
      have hpow_nonneg : 0 ≤ u x ^ (q - 1) := Real.rpow_nonneg hu_nonneg _
      rw [abs_of_nonneg hpow_nonneg]
      exact mul_le_mul hq_abs hpow_bd hpow_nonneg (by positivity)
    have hfactor_ae :
        ∀ᵐ x ∂Gaussian.gaussianMeasureEuc n, ‖q * u x ^ (q - 1)‖ ≤ max ((|gaussianGrossQ T| + 1) * (1 + ε) ^ (gaussianGrossQ T - 1)) 1 := by
      refine ae_of_all _ ?_
      intro x
      calc
        ‖q * u x ^ (q - 1)‖ ≤ (|gaussianGrossQ T| + 1) * (1 + ε) ^ (gaussianGrossQ T - 1) := hfactor_bd x
        _ ≤ max ((|gaussianGrossQ T| + 1) * (1 + ε) ^ (gaussianGrossQ T - 1)) 1 := le_max_left _ _
    exact hLu_int.bdd_mul (c := max ((|gaussianGrossQ T| + 1) * (1 + ε) ^ (gaussianGrossQ T - 1)) 1) hmeas hfactor_ae
  · -- Integrability of the Dirichlet term follows from Γ(u) integrability and bounded weight.
    let u := gaussianUεEuc n f ε t
    let q := gaussianGrossQ t
    rcases gaussianUεEuc_fderiv_polynomial_growth hsmooth ht.1 with
      ⟨Cu, mu, hCu, hmu, hu_fderiv⟩
    have hu2 : ContDiff ℝ 2 u := gaussianUεEuc_contDiff_two_of_smoothInput hsmooth
    have hGamma_int :
        Integrable (fun x => Gaussian.carreduChampSelfEuc u x) (Gaussian.gaussianMeasureEuc n) :=
      Gaussian.carreduChampSelfEuc_integrable u hu2 ⟨Cu, mu, hCu, hmu, by
        intro x
        simpa [_root_.norm_iteratedFDeriv_one] using hu_fderiv x⟩
    have hmeas :
        AEStronglyMeasurable (fun x => q * (q - 1) * u x ^ (q - 2))
          (Gaussian.gaussianMeasureEuc n) := by
      have hu_cont : Continuous u := hu2.continuous
      have hpow_cont : Continuous (fun x : Gaussian.GaussianSpaceEuc n => u x ^ (q - 2)) := by
        refine continuous_iff_continuousAt.2 ?_
        intro x
        have hu_pos : 0 < u x := gaussianUεEuc_pos (n := n) (f := f) (ε := ε) (t := t)
          (fun y => (hsmooth.range y).1) hε x
        exact
          (Real.continuousAt_rpow_const (u x) (q - 2) (Or.inl hu_pos.ne')).comp
            hu_cont.continuousAt
      exact ((continuous_const.mul hpow_cont).aestronglyMeasurable)
    have hfactor_ae :
        ∀ᵐ x ∂Gaussian.gaussianMeasureEuc n,
          ‖q * (q - 1) * u x ^ (q - 2)‖ ≤ max ((|gaussianGrossQ T * (gaussianGrossQ T - 1)| + 1) * (1 + ε) ^ (gaussianGrossQ T - 2)) 1 := by
      refine ae_of_all _ ?_
      intro x
      have hu_range := gaussianUεEuc_range (ε := ε) (t := t) hsmooth x
      have hu_nonneg : 0 ≤ u x := le_trans hε.le hu_range.1
      have hq_ge2 : 2 ≤ q := gaussianGrossQ_two_le_of_mem_Ioo ht
      have hq_le3 : q ≤ gaussianGrossQ T := gaussianGrossQ_le_endpoint_of_mem_Ioo ht
      have hpow_bd : u x ^ (q - 2) ≤ (1 + ε) ^ (gaussianGrossQ T - 2) := by
        calc
          u x ^ (q - 2) ≤ (1 + ε) ^ (q - 2) := by
            exact Real.rpow_le_rpow hu_nonneg hu_range.2 (by linarith)
          _ ≤ (1 + ε) ^ (gaussianGrossQ T - 2) := by
            exact Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1 + ε) (by linarith)
      have hfactor :
          ‖q * (q - 1) * u x ^ (q - 2)‖ ≤ (|gaussianGrossQ T * (gaussianGrossQ T - 1)| + 1) * (1 + ε) ^ (gaussianGrossQ T - 2) := by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have hq_nonneg : 0 ≤ q := by
          linarith [hq_ge2]
        have hqm_nonneg : 0 ≤ q - 1 := by linarith
        rw [abs_of_nonneg hq_nonneg, abs_of_nonneg hqm_nonneg]
        have hpow_nonneg : 0 ≤ u x ^ (q - 2) := Real.rpow_nonneg hu_nonneg _
        rw [abs_of_nonneg hpow_nonneg]
        have hcoef : q * (q - 1) ≤ (|gaussianGrossQ T * (gaussianGrossQ T - 1)| + 1) := by
          have h2 : gaussianGrossQ T * (gaussianGrossQ T - 1) ≤
              |gaussianGrossQ T * (gaussianGrossQ T - 1)| := le_abs_self _
          nlinarith [mul_nonneg (sub_nonneg.2 hq_le3)
            (by linarith : (0 : ℝ) ≤ gaussianGrossQ T + q - 1)]
        calc
          q * (q - 1) * u x ^ (q - 2)
              ≤ (|gaussianGrossQ T * (gaussianGrossQ T - 1)| + 1) * u x ^ (q - 2) :=
                mul_le_mul_of_nonneg_right hcoef hpow_nonneg
          _ ≤ (|gaussianGrossQ T * (gaussianGrossQ T - 1)| + 1) * (1 + ε) ^ (gaussianGrossQ T - 2) :=
                mul_le_mul_of_nonneg_left hpow_bd (by positivity)
      calc
        ‖q * (q - 1) * u x ^ (q - 2)‖ ≤ (|gaussianGrossQ T * (gaussianGrossQ T - 1)| + 1) * (1 + ε) ^ (gaussianGrossQ T - 2) := hfactor
        _ ≤ max ((|gaussianGrossQ T * (gaussianGrossQ T - 1)| + 1) * (1 + ε) ^ (gaussianGrossQ T - 2)) 1 := le_max_left _ _
    exact hGamma_int.bdd_mul (c := max ((|gaussianGrossQ T * (gaussianGrossQ T - 1)| + 1) * (1 + ε) ^ (gaussianGrossQ T - 2)) 1) hmeas hfactor_ae

theorem mooGaussianAεSmoothGeneratorCancellationStep_theorem :
    MooGaussianAεSmoothGeneratorCancellationStep T :=
  mooGaussianAεSmoothGeneratorCancellationStep_of_input
    mooGaussianAεSmoothGeneratorCancellationInput_theorem

end

end Gaussian
