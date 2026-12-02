import Gaussian.Borell.CommonAdvanced
import Gaussian.Borell.BivariateIBP.Generator
import Gaussian.Borell.BivariateIBP.ArithmeticHelpers
import Gaussian.Borell.BivariateIBP.Measurability
import Gaussian.Borell.RtPath.BoundaryValues
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.MeasureTheory.Integral.DominatedConvergence

import Gaussian.OU.Kernel
import Gaussian.OU.KernelDerivatives
import Gaussian.OU.PolynomialGrowth.PathBounds
open Finset
namespace Gaussian

open BigOperators Real _root_.MeasureTheory

open Classical

/-!
# Pointwise comparison for the Ornstein–Uhlenbeck semigroup

This file proves a parabolic comparison principle for the Ornstein–Uhlenbeck (OU) semigroup
`P_t = ornsteinUhlenbeck' n t` on `Fin n → ℝ` with the standard Gaussian measure, as used in the
Bakry–Ledoux proof of Borell's inequality in Mossel–Neeman (*Robust optimality of Gaussian noise
stability*).

## Main results

* `ornsteinUhlenbeck'_comparison_subsolution_of_hasDerivAt`: if `∂ₛF ≤ L F` on `(0,t)`, where
  `L = ouGenerator` is the OU generator, then `F(t,x) ≤ P_t(F(0,·))(x)`. The theorem assumes the
  derivative identity for `h(s) = P_s(F(t-s))(x)` and the continuity of `h` on `[0,t]`.
* `integral_fderiv_comp_ouPathDeriv_eq_ornsteinUhlenbeck'_ouGenerator`: the integral of
  `Dg(ρ(s) x + σ(s) z)` applied to the time derivative of the path `s ↦ ρ(s) x + σ(s) z` equals
  `P_s(L g)(x)`; this is the Gaussian integration-by-parts (IBP) step in the derivative of
  `h`.
* `continuousOn_ornsteinUhlenbeck'_comp_of_dominated`: continuity of `h` on `[0,t]` under a
  uniform polynomial growth bound on `F`.

The file also proves integrability of polynomial-growth functions along the path
`ouPath s x z = ρ(s) x + σ(s) z` (with `ρ(s) = e^{-s}`, `σ(s) = √(1 - e^{-2s})`), the monotonicity
of `P_t`, and the local bounds on `ouPathDeriv` used for differentiation under the integral.
-/

section Kernel

end Kernel

section KernelDerivatives


end KernelDerivatives

section TimePath

variable {n : ℕ}



end TimePath

section DominatedHelpers

variable {n : ℕ}

/-!
### Integrability of polynomial-growth functions along the OU path

These justify the Bochner-integral linearity steps (moving finite sums and constants outside
integrals) in `integral_fderiv_comp_ouPathDeriv_eq_ornsteinUhlenbeck'_ouGenerator`.
-/

lemma mul_one_add_rpow_le_two_mul_one_add_rpow_add_one {r m : ℝ} (hr : 0 ≤ r) (hm : 0 ≤ m) :
    r * (1 + r ^ m) ≤ 2 * (1 + r ^ (m + 1)) := by
  by_cases h : r ≤ 1
  · have hr' : r ≤ 1 := h
    have hrpow : r ^ m ≤ 1 := by
      simpa using Real.rpow_le_one hr hr' hm
    calc
      r * (1 + r ^ m) ≤ r * (1 + 1) := by gcongr
      _ = 2 * r := by ring
      _ ≤ 2 * 1 := by gcongr
      _ ≤ 2 * (1 + r ^ (m + 1)) := by
            have : (0 : ℝ) ≤ r ^ (m + 1) := Real.rpow_nonneg hr _
            nlinarith
  · have hr1 : 1 ≤ r := le_of_not_ge h
    have hrpos : 0 < r := lt_of_lt_of_le (by norm_num) hr1
    have hone : (1 : ℝ) ≤ r ^ m := by
      simpa using Real.one_le_rpow hr1 hm
    have hrpow_add : r * (r ^ m) = r ^ (m + 1) := by
      have hrpow_add' : r ^ (m + 1) = r ^ m * r := by
        simpa [Real.rpow_one, add_assoc] using (Real.rpow_add hrpos m (1 : ℝ))
      calc r * (r ^ m) = (r ^ m) * r := by simp [mul_comm]
           _ = r ^ (m + 1) := hrpow_add'.symm
    have hr_le : r ≤ r ^ (m + 1) := by
      have : r * (1 : ℝ) ≤ r * (r ^ m) := mul_le_mul_of_nonneg_left hone (le_of_lt hrpos)
      simpa [mul_one, hrpow_add] using this
    calc
      r * (1 + r ^ m) = r + r * (r ^ m) := by ring
      _ ≤ r ^ (m + 1) + r ^ (m + 1) := by nlinarith [hr_le, hrpow_add]
      _ = 2 * r ^ (m + 1) := by ring
      _ ≤ 2 * (1 + r ^ (m + 1)) := by
            have : (0 : ℝ) ≤ r ^ (m + 1) := Real.rpow_nonneg (le_of_lt hrpos) _
            nlinarith

  lemma continuous_ouPath_z (s : ℝ) (x : Fin n → ℝ) :
      Continuous (fun z : Fin n → ℝ => ouPath (n := n) s x z) := by
    -- `z ↦ σ(s) • z + ρ(s) • x` is affine in `z`.
    have hlin : Continuous fun z : Fin n → ℝ => ouSigma s • z := by
      exact (continuous_const : Continuous fun _ : Fin n → ℝ => ouSigma s).smul continuous_id
    have hconst : Continuous fun _ : Fin n → ℝ => ouRho s • x := by
      simpa using (continuous_const : Continuous fun _ : Fin n → ℝ => ouRho s • x)
    have hsum : Continuous (fun z : Fin n → ℝ => ouSigma s • z + ouRho s • x) := by
      change Continuous ((fun z : Fin n → ℝ => ouSigma s • z) + fun _ => ouRho s • x)
      exact hlin.add hconst
    convert hsum using 1
    ext z i
    simp [ouPath, Pi.add_apply, Pi.smul_apply, add_comm]

lemma continuous_ouPath_time (x z : Fin n → ℝ) :
    Continuous (fun s : ℝ => ouPath (n := n) s x z) := by
  -- Coordinatewise continuity; `Real.sqrt` and `Real.exp` are continuous.
  refine continuous_pi ?_
  intro i
  have : Continuous (fun s : ℝ => ouRho s * x i + ouSigma s * z i) := by
    simpa [ouRho, ouSigma] using (by
      continuity : Continuous (fun s : ℝ => Real.exp (-s) * x i + Real.sqrt (1 - Real.exp (-2 * s)) * z i))
  simpa [ouPath, mul_assoc, add_assoc, add_comm, add_left_comm] using this

/-- A single polynomial-growth bound for `g` implies `z ↦ g (ouPath s x z)` is Gaussian integrable
for each `s ≥ 0`. -/
lemma integrable_comp_ouPath_of_polynomial_growth
    (s : ℝ) (hs : 0 ≤ s) (x : Fin n → ℝ)
    {g : (Fin n → ℝ) → ℝ} (hg_cont : Continuous g)
    {C m : ℝ} (hC : 0 < C) (hm : 0 ≤ m)
    (hg_bound : ∀ y, ‖g y‖ ≤ C * (1 + ‖y‖ ^ m)) :
    let γn : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    Integrable (fun z : Fin n → ℝ => g (ouPath (n := n) s x z)) γn := by
  intro γn
  -- Dominate by a `z`-polynomial using `‖ouPath‖ ≤ ‖x‖ + ‖z‖`.
  set K : ℝ := 1 + (2 : ℝ) ^ m * ‖x‖ ^ m + (2 : ℝ) ^ m
  have hK : 0 ≤ K := poly_growth_const_K_nonneg x m hm
  have hdom :
      Integrable (fun z : Fin n → ℝ => (C * K) * (1 + ‖z‖ ^ m)) γn := by
    simpa [γn, mul_assoc] using (polynomial_times_gaussian_integrable (n := n) (C * K) m hm)
  have hmeas : AEStronglyMeasurable (fun z : Fin n → ℝ => g (ouPath (n := n) s x z)) γn :=
    (hg_cont.comp (continuous_ouPath_z (n := n) s x)).aestronglyMeasurable
  refine Integrable.mono' hdom hmeas ?_
  refine ae_of_all _ ?_
  intro z
  have hpoly : 1 + ‖ouPath (n := n) s x z‖ ^ m ≤ K * (1 + ‖z‖ ^ m) := by
    simpa [K] using ouPath_one_add_rpow_bound (n := n) s hs x z m hm
  calc
    ‖g (ouPath (n := n) s x z)‖
        ≤ C * (1 + ‖ouPath (n := n) s x z‖ ^ m) := hg_bound _
    _ ≤ C * (K * (1 + ‖z‖ ^ m)) := by gcongr
    _ = (C * K) * (1 + ‖z‖ ^ m) := by ring

/-- If `g` has polynomial growth, then `z ↦ z i * g (ouPath s x z)` is Gaussian integrable. -/
lemma integrable_mul_coord_comp_ouPath_of_polynomial_growth
    (s : ℝ) (hs : 0 ≤ s) (x : Fin n → ℝ) (i : Fin n)
    {g : (Fin n → ℝ) → ℝ} (hg_cont : Continuous g)
    {C m : ℝ} (hC : 0 < C) (hm : 0 ≤ m)
    (hg_bound : ∀ y, ‖g y‖ ≤ C * (1 + ‖y‖ ^ m)) :
    let γn : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    Integrable (fun z : Fin n → ℝ => z i * g (ouPath (n := n) s x z)) γn := by
  intro γn
  -- Dominate by a `z`-polynomial using `‖ouPath‖ ≤ ‖x‖ + ‖z‖` and `‖z i‖ ≤ ‖z‖`.
  set K : ℝ := 1 + (2 : ℝ) ^ m * ‖x‖ ^ m + (2 : ℝ) ^ m
  have hm' : 0 ≤ m + 1 := add_nonneg hm (by norm_num)
  have hdom :
      Integrable (fun z : Fin n → ℝ => (2 * (C * K)) * (1 + ‖z‖ ^ (m + 1))) γn := by
    simpa [γn, mul_assoc, mul_left_comm, mul_comm] using
      (polynomial_times_gaussian_integrable (n := n) (2 * (C * K)) (m + 1) hm')
  have hmeas :
      AEStronglyMeasurable (fun z : Fin n → ℝ => z i * g (ouPath (n := n) s x z)) γn := by
    have h1 : AEStronglyMeasurable (fun z : Fin n → ℝ => z i) γn :=
      (continuous_apply i).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun z : Fin n → ℝ => g (ouPath (n := n) s x z)) γn :=
      (hg_cont.comp (continuous_ouPath_z (n := n) s x)).aestronglyMeasurable
    change AEStronglyMeasurable
      ((fun z : Fin n → ℝ => z i) * fun z => g (ouPath (n := n) s x z)) γn
    exact h1.mul h2
  refine Integrable.mono' hdom hmeas ?_
  refine ae_of_all _ ?_
  intro z
  have hpoly : 1 + ‖ouPath (n := n) s x z‖ ^ m ≤ K * (1 + ‖z‖ ^ m) := by
    simpa [K] using ouPath_one_add_rpow_bound (n := n) s hs x z m hm
  have hcoord : ‖z i‖ ≤ ‖z‖ := by
    -- `‖z‖` is the sup-norm on `Fin n → ℝ`.
    have hi : ‖z i‖₊ ≤ ‖z‖₊ := by
      change ‖z i‖₊ ≤ Finset.univ.sup fun j : Fin n => ‖z j‖₊
      exact Finset.le_sup (s := (Finset.univ : Finset (Fin n))) (f := fun j : Fin n => ‖z j‖₊)
        (by simp : i ∈ (Finset.univ : Finset (Fin n)))
    exact_mod_cast hi
  calc
    ‖z i * g (ouPath (n := n) s x z)‖
        ≤ ‖z i‖ * ‖g (ouPath (n := n) s x z)‖ := by simp [norm_mul]
    _ ≤ ‖z‖ * ‖g (ouPath (n := n) s x z)‖ := by
          gcongr
    _ ≤ ‖z‖ * (C * (1 + ‖ouPath (n := n) s x z‖ ^ m)) := by
          gcongr
          exact hg_bound _
    _ ≤ ‖z‖ * (C * (K * (1 + ‖z‖ ^ m))) := by gcongr
    _ = (C * K) * (‖z‖ * (1 + ‖z‖ ^ m)) := by ring
    _ ≤ (C * K) * (2 * (1 + ‖z‖ ^ (m + 1))) := by
          have hz : 0 ≤ ‖z‖ := norm_nonneg z
          have := mul_one_add_rpow_le_two_mul_one_add_rpow_add_one (r := ‖z‖) (m := m) hz hm
          gcongr
    _ = (2 * (C * K)) * (1 + ‖z‖ ^ (m + 1)) := by ring

/-!
### Specialized integrability lemmas for gradients along OU path

These lemmas specialize the general polynomial-growth integrability results
for the specific case of gradient components of C² functions.
-/

/-- Integrability of `gradient' g (ouPath s x z) i` under Gaussian measure. -/
lemma integrable_gradient_comp_ouPath
    (s : ℝ) (hs : 0 ≤ s) (x : Fin n → ℝ) (i : Fin n)
    {g : (Fin n → ℝ) → ℝ} (hg : ContDiff ℝ 2 g)
    {C m : ℝ} (hC : 0 < C) (hm : 0 ≤ m)
    (hgrad_bound : ∀ j y, ‖gradient' g y j‖ ≤ C * (1 + ‖y‖ ^ m)) :
    let γn : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    Integrable (fun z : Fin n → ℝ => gradient' g (ouPath (n := n) s x z) i) γn := by
  intro γn
  exact integrable_comp_ouPath_of_polynomial_growth s hs x
    (continuous_gradient'' i hg) hC hm (fun y => hgrad_bound i y)

/-- Integrability of `z i * gradient' g (ouPath s x z) i` under Gaussian measure. -/
lemma integrable_coord_mul_gradient_comp_ouPath
    (s : ℝ) (hs : 0 ≤ s) (x : Fin n → ℝ) (i : Fin n)
    {g : (Fin n → ℝ) → ℝ} (hg : ContDiff ℝ 2 g)
    {C m : ℝ} (hC : 0 < C) (hm : 0 ≤ m)
    (hgrad_bound : ∀ j y, ‖gradient' g y j‖ ≤ C * (1 + ‖y‖ ^ m)) :
    let γn : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    Integrable (fun z : Fin n → ℝ => z i * gradient' g (ouPath (n := n) s x z) i) γn := by
  intro γn
  exact integrable_mul_coord_comp_ouPath_of_polynomial_growth s hs x i
    (g := fun y => gradient' g y i) (C := C) (m := m)
    (continuous_gradient'' i hg) hC hm (fun y => hgrad_bound i y)

/-- Integrability of `(ouPath s x z) i * gradient' g (ouPath s x z) i` (drift times gradient). -/
lemma integrable_ouPath_coord_mul_gradient_comp_ouPath
    (s : ℝ) (hs : 0 ≤ s) (x : Fin n → ℝ) (i : Fin n)
    {g : (Fin n → ℝ) → ℝ} (hg : ContDiff ℝ 2 g)
    {C m : ℝ} (hC : 0 < C) (hm : 0 ≤ m)
    (hgrad_bound : ∀ j y, ‖gradient' g y j‖ ≤ C * (1 + ‖y‖ ^ m)) :
    let γn : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    Integrable (fun z : Fin n → ℝ => (ouPath (n := n) s x z i) * gradient' g (ouPath (n := n) s x z) i) γn := by
  intro γn
  set ρ : ℝ := ouRho s
  set σ : ℝ := ouSigma s
  have hEq : (fun z : Fin n → ℝ => (ouPath (n := n) s x z i) * gradient' g (ouPath (n := n) s x z) i) =
      fun z => (ρ * x i) * gradient' g (ouPath (n := n) s x z) i +
               σ * (z i * gradient' g (ouPath (n := n) s x z) i) := by
    funext z
    simp only [ouPath, ρ, σ]
    ring
  have h1 : Integrable (fun z => (ρ * x i) * gradient' g (ouPath (n := n) s x z) i) γn :=
    (integrable_gradient_comp_ouPath s hs x i hg hC hm hgrad_bound).const_mul (ρ * x i)
  have h2 : Integrable (fun z => σ * (z i * gradient' g (ouPath (n := n) s x z) i)) γn :=
    (integrable_coord_mul_gradient_comp_ouPath s hs x i hg hC hm hgrad_bound).const_mul σ
  rw [hEq]
  change Integrable
    ((fun z => (ρ * x i) * gradient' g (ouPath (n := n) s x z) i) +
      fun z => σ * (z i * gradient' g (ouPath (n := n) s x z) i)) γn
  exact h1.add h2

/-- Under a single polynomial-growth bound for `g`, the map
`s ↦ ∫ g(ouPath s x z) dγ(z)` is continuous on `[0,t]`. -/
lemma continuousOn_integral_comp_ouPath_of_polynomial_growth
    (t : ℝ) (x : Fin n → ℝ)
    {g : (Fin n → ℝ) → ℝ} (hg_cont : Continuous g)
    {C m : ℝ} (hC : 0 < C) (hm : 0 ≤ m)
    (hg_bound : ∀ y, ‖g y‖ ≤ C * (1 + ‖y‖ ^ m)) :
    let γn : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    ContinuousOn (fun s : ℝ => ∫ z : Fin n → ℝ, g (ouPath (n := n) s x z) ∂γn)
      (Set.Icc (0 : ℝ) t) := by
  intro γn
  set K : ℝ := 1 + (2 : ℝ) ^ m * ‖x‖ ^ m + (2 : ℝ) ^ m
  have hK : 0 ≤ K := poly_growth_const_K_nonneg x m hm
  set bound : (Fin n → ℝ) → ℝ := fun z => (C * K) * (1 + ‖z‖ ^ m)
  have hbound_int : Integrable bound γn := by
    simpa [γn, bound, mul_assoc] using (polynomial_times_gaussian_integrable (n := n) (C * K) m hm)
  refine MeasureTheory.continuousOn_of_dominated (μ := γn)
    (F := fun s z => g (ouPath (n := n) s x z)) (bound := bound) (s := Set.Icc (0 : ℝ) t)
    ?_ ?_ hbound_int ?_
  · intro s hs
    -- Measurability from continuity in `z`.
    exact (hg_cont.comp (continuous_ouPath_z (n := n) s x)).aestronglyMeasurable
  · intro s hs
    -- Pointwise domination by `bound`, uniform for `s ∈ [0,t]`.
    have hs0 : 0 ≤ s := hs.1
    refine ae_of_all _ ?_
    intro z
    have hpoly : 1 + ‖ouPath (n := n) s x z‖ ^ m ≤ K * (1 + ‖z‖ ^ m) := by
      simpa [K] using ouPath_one_add_rpow_bound s hs0 x z m hm
    calc
      ‖g (ouPath (n := n) s x z)‖
          ≤ C * (1 + ‖ouPath (n := n) s x z‖ ^ m) := hg_bound _
      _ ≤ C * (K * (1 + ‖z‖ ^ m)) := by gcongr
      _ = bound z := by simp [bound, mul_assoc, mul_left_comm, mul_comm, mul_add]
  · -- Almost-everywhere continuity in `s`, for each fixed `z`.
    refine ae_of_all _ ?_
    intro z
    have hcont :
        ContinuousOn (fun s : ℝ => g (ouPath (n := n) s x z)) (Set.Icc (0 : ℝ) t) := by
      have : Continuous fun s : ℝ => g (ouPath (n := n) s x z) :=
        hg_cont.comp (continuous_ouPath_time (n := n) x z)
      exact this.continuousOn
    exact hcont

/-- Chain rule for the time-dependent Mehler path: differentiate `s ↦ g (ouPath s x z)`. -/
lemma hasDerivAt_comp_ouPath
    {s : ℝ} (hs : 0 < s) (x z : Fin n → ℝ)
    {g : (Fin n → ℝ) → ℝ} (hg : DifferentiableAt ℝ g (ouPath (n := n) s x z)) :
    HasDerivAt (fun r : ℝ => g (ouPath (n := n) r x z))
      ((fderiv ℝ g (ouPath (n := n) s x z)) (ouPathDeriv (n := n) s x z)) s := by
  have hf :
      HasFDerivAt (fun r : ℝ => ouPath (n := n) r x z)
        (ContinuousLinearMap.toSpanSingleton ℝ (ouPathDeriv (n := n) s x z)) s :=
    (hasDerivAt_ouPath (n := n) (s := s) hs x z).hasFDerivAt
  have hg' : HasFDerivAt g (fderiv ℝ g (ouPath (n := n) s x z)) (ouPath (n := n) s x z) :=
    hg.hasFDerivAt
  have hcomp :
      HasFDerivAt (fun r : ℝ => g (ouPath (n := n) r x z))
        ((fderiv ℝ g (ouPath (n := n) s x z)).comp
          (ContinuousLinearMap.toSpanSingleton ℝ (ouPathDeriv (n := n) s x z))) s :=
    hg'.comp s hf
  have hderiv := hcomp.hasDerivAt
  simpa [ContinuousLinearMap.comp_apply] using hderiv

end DominatedHelpers

section Order

variable {n : ℕ}

/-!
## Order preservation

`P_t` is monotone: if `f ≤ g` pointwise, then `P_t f ≤ P_t g` pointwise. This is immediate from
the integral representation.
-/

lemma gaussianNoiseOp_mono (n : ℕ) (ρ : ℝ) {f g : (Fin n → ℝ) → ℝ}
    (hfg : ∀ x, f x ≤ g x)
    (x : Fin n → ℝ)
    (hf_int : Integrable (fun z : Fin n → ℝ =>
      f (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i))
      (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))
    (hg_int : Integrable (fun z : Fin n → ℝ =>
      g (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i))
      (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))
    :
    gaussianNoiseOp n ρ f x ≤ gaussianNoiseOp n ρ g x := by
  unfold gaussianNoiseOp
  refine MeasureTheory.integral_mono hf_int hg_int ?_
  intro z
  exact hfg (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i)

lemma ornsteinUhlenbeck'_mono (n : ℕ) (t : ℝ) {f g : (Fin n → ℝ) → ℝ}
    (hfg : ∀ x, f x ≤ g x)
    (x : Fin n → ℝ)
    (hf_int : Integrable (fun z : Fin n → ℝ =>
      f (fun i => Real.exp (-t) * x i + Real.sqrt (1 - (Real.exp (-t)) ^ 2) * z i))
      (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))
    (hg_int : Integrable (fun z : Fin n → ℝ =>
      g (fun i => Real.exp (-t) * x i + Real.sqrt (1 - (Real.exp (-t)) ^ 2) * z i))
      (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))
    :
    ornsteinUhlenbeck' n t f x ≤ ornsteinUhlenbeck' n t g x := by
  simp [ornsteinUhlenbeck']
  exact gaussianNoiseOp_mono n (Real.exp (-t)) hfg x hf_int hg_int

end Order

section ChainRuleIBP

variable {n : ℕ}

/-!
## Chain rule and integration by parts for affine composition

The Gaussian integration-by-parts identity used in the comparison argument is

`∫ z, zᵢ * (∂ᵢ g)(ρx + σz) dγ = σ * ∫ z, (∂ᵢᵢ g)(ρx + σz) dγ`.

It follows in two steps:
1. `∂/∂zᵢ [ (∂ᵢ g)(ρx + σz) ] = σ * (∂ᵢᵢ g)(ρx + σz)` (`gradient_gradient_comp_ouPath'`);
2. `gaussianIBP_poly` applied to the function `z ↦ (∂ᵢ g)(ρx + σz)`.
-/

/-- The OU path `z ↦ ouPath s x z` is differentiable. -/
lemma differentiable_ouPath (s : ℝ) (x : Fin n → ℝ) :
    Differentiable ℝ (fun z : Fin n → ℝ => ouPath (n := n) s x z) := fun z =>
  (hasFDerivAt_ouPath (n := n) s x z).differentiableAt

/-- For `h z := gradient' g (ouPath s x z) i`, the `i`-th partial derivative `gradient' h z i`
equals `ouSigma s * gradient' (gradient' g _ i) (ouPath s x z) i`.

The hypotheses are that `∂ᵢ g` is `C¹` (which follows from `ContDiff ℝ 2 g`) and that `h` is
differentiable. -/
lemma gradient_gradient_comp_ouPath'
    (s : ℝ) (x : Fin n → ℝ) (i : Fin n)
    (g : (Fin n → ℝ) → ℝ)
    (hgi_c1 : ContDiff ℝ 1 (fun y : Fin n → ℝ => gradient' g y i))
    (hh_diff : Differentiable ℝ (fun z => gradient' g (ouPath (n := n) s x z) i)) :
    let h : (Fin n → ℝ) → ℝ := fun z => gradient' g (ouPath (n := n) s x z) i
    (fun z => gradient' h z i) =
      fun z => ouSigma s * gradient' (fun y => gradient' g y i) (ouPath (n := n) s x z) i := by
  intro h
  funext z
  have hgi_diff : DifferentiableAt ℝ (fun y : Fin n → ℝ => gradient' g y i) (ouPath (n := n) s x z) :=
    (hgi_c1.contDiffAt.differentiableAt (by decide : (1 : WithTop ℕ∞) ≠ 0))
  have hz_diff : DifferentiableAt ℝ h z := hh_diff.differentiableAt
  have hpath :
      HasFDerivAt (fun w : Fin n → ℝ => ouPath (n := n) s x w)
        (ouSigma s • (1 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) z :=
    hasFDerivAt_ouPath (n := n) s x z
  have hcomp :
      HasFDerivAt (fun w : Fin n → ℝ => (fun y : Fin n → ℝ => gradient' g y i) (ouPath (n := n) s x w))
        ((fderiv ℝ (fun y : Fin n → ℝ => gradient' g y i) (ouPath (n := n) s x z)).comp
          (ouSigma s • (1 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)))) z :=
    hgi_diff.hasFDerivAt.comp z hpath
  have hfderiv :
      fderiv ℝ h z =
        (fderiv ℝ (fun y : Fin n → ℝ => gradient' g y i) (ouPath (n := n) s x z)).comp
          (ouSigma s • (1 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) :=
    hcomp.fderiv
  have hgi_grad :
      fderiv ℝ (fun y : Fin n → ℝ => gradient' g y i) (ouPath (n := n) s x z) (Pi.single i 1) =
        gradient' (fun y : Fin n → ℝ => gradient' g y i) (ouPath (n := n) s x z) i :=
    (gradient_eq_fderiv (n := n) (f := fun y : Fin n → ℝ => gradient' g y i)
        (y := ouPath (n := n) s x z) i hgi_diff).symm
  have hgrad_eq :
      gradient' h z i = fderiv ℝ h z (Pi.single i 1) :=
    gradient_eq_fderiv (n := n) (f := h) (y := z) i hz_diff
  simp only [hgrad_eq, hfderiv, hgi_grad, ContinuousLinearMap.comp_apply,
    smul_apply, one_apply_eq_self, ContinuousLinearMap.map_smul, smul_eq_mul]

/-- For `h z := gradient' g (ouPath s x z) i`, the `i`-th partial derivative `gradient' h z i`
equals `ouSigma s * gradient' (gradient' g _ i) (ouPath s x z) i`, assuming `∂ᵢ g` is `C²`
(which follows from `ContDiff ℝ 3 g`). -/
lemma gradient_gradient_comp_ouPath
    (s : ℝ) (x : Fin n → ℝ) (i : Fin n)
    (g : (Fin n → ℝ) → ℝ)
    (hgi_c2 : ContDiff ℝ 2 (fun y : Fin n → ℝ => gradient' g y i)) :
    let h : (Fin n → ℝ) → ℝ := fun z => gradient' g (ouPath (n := n) s x z) i
    (fun z => gradient' h z i) =
      fun z => ouSigma s * gradient' (fun y => gradient' g y i) (ouPath (n := n) s x z) i := by
  have hgi_c1 : ContDiff ℝ 1 (fun y : Fin n → ℝ => gradient' g y i) := hgi_c2.of_le (by norm_num)
  have hg1 : Differentiable ℝ (fun y : Fin n → ℝ => gradient' g y i) :=
    hgi_c1.differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0)
  have hh_diff : Differentiable ℝ (fun z => gradient' g (ouPath (n := n) s x z) i) :=
    hg1.comp (differentiable_ouPath s x)
  exact gradient_gradient_comp_ouPath' s x i g hgi_c1 hh_diff

/-- Polynomial growth of `z ↦ gradient' g (ouPath s x z) i` from polynomial growth of `gradient' g`.

If `gradient' g` has polynomial growth with constants `C₁, m₁`, and `s ≥ 0`, then the composition
with `ouPath` also has polynomial growth. The new constant is `C₁ * K` where
`K = 1 + 2^m₁ * ‖x‖^m₁ + 2^m₁`. -/
lemma polynomial_growth_gradient_comp_ouPath
    (s : ℝ) (x : Fin n → ℝ) (i : Fin n)
    (g : (Fin n → ℝ) → ℝ)
    (hs : 0 ≤ s)
    (C₁ m₁ : ℝ) (hC₁_pos : 0 < C₁) (hm₁_nn : 0 ≤ m₁)
    (hgrad_bound : ∀ i y, ‖gradient' g y i‖ ≤ C₁ * (1 + ‖y‖ ^ m₁)) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ z, ‖gradient' g (ouPath (n := n) s x z) i‖ ≤ C * (1 + ‖z‖ ^ m) := by
  refine ⟨C₁ * (1 + (2 : ℝ) ^ m₁ * ‖x‖ ^ m₁ + (2 : ℝ) ^ m₁), m₁, ?_, hm₁_nn, ?_⟩
  · have hK_pos : 0 < 1 + (2 : ℝ) ^ m₁ * ‖x‖ ^ m₁ + (2 : ℝ) ^ m₁ := poly_growth_const_K_pos x m₁ hm₁_nn
    nlinarith
  · intro z
    have h1 :
        1 + ‖ouPath (n := n) s x z‖ ^ m₁ ≤
          (1 + (2 : ℝ) ^ m₁ * ‖x‖ ^ m₁ + (2 : ℝ) ^ m₁) * (1 + ‖z‖ ^ m₁) :=
      ouPath_one_add_rpow_bound s hs x z m₁ hm₁_nn
    have hz : ‖gradient' g (ouPath (n := n) s x z) i‖ ≤ C₁ * (1 + ‖ouPath (n := n) s x z‖ ^ m₁) :=
      hgrad_bound i (ouPath (n := n) s x z)
    calc
      ‖gradient' g (ouPath (n := n) s x z) i‖
          ≤ C₁ * (1 + ‖ouPath (n := n) s x z‖ ^ m₁) := hz
      _ ≤ C₁ * ((1 + (2 : ℝ) ^ m₁ * ‖x‖ ^ m₁ + (2 : ℝ) ^ m₁) * (1 + ‖z‖ ^ m₁)) := by gcongr
      _ = (C₁ * (1 + (2 : ℝ) ^ m₁ * ‖x‖ ^ m₁ + (2 : ℝ) ^ m₁)) * (1 + ‖z‖ ^ m₁) := by ring

/-- Polynomial growth of `fderiv h` where `h z = gradient' g (ouPath s x z) i`.

If every partial derivative of `h` satisfies
`‖gradient' h z j‖ ≤ |σ(s)| * C₂ * (1 + ‖ouPath s x z‖ ^ m₂)` (hypothesis `hgrad_h`), and `s ≥ 0`,
then `‖fderiv h z‖ ≤ C * (1 + ‖z‖ ^ m₂)` for an explicit `C > 0`. -/
lemma polynomial_growth_fderiv_gradient_comp_ouPath
    (s : ℝ) (x : Fin n → ℝ)
    (h : (Fin n → ℝ) → ℝ)
    (hs : 0 ≤ s)
    (hh_diff : Differentiable ℝ h)
    (C₂ m₂ : ℝ) (hC₂_pos : 0 < C₂) (hm₂_nn : 0 ≤ m₂)
    (hgrad_h : ∀ z j, ‖gradient' h z j‖ ≤ |ouSigma s| * (C₂ * (1 + ‖ouPath (n := n) s x z‖ ^ m₂))) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ z, ‖fderiv ℝ h z‖ ≤ C * (1 + ‖z‖ ^ m) := by
  refine ⟨1 + (n : ℝ) * |ouSigma s| * C₂ * (1 + (2 : ℝ) ^ m₂ * ‖x‖ ^ m₂ + (2 : ℝ) ^ m₂),
    m₂, ?_, hm₂_nn, ?_⟩
  · exact fderiv_growth_const_pos' n (ouSigma s) C₂ (1 + (2 : ℝ) ^ m₂ * ‖x‖ ^ m₂ + (2 : ℝ) ^ m₂)
      (le_of_lt hC₂_pos) (poly_growth_const_K_nonneg x m₂ hm₂_nn)
  · intro z
    -- Turn coordinate bounds into an operator norm bound using `opNorm_le_sum_apply_single`.
    have hz_diff : DifferentiableAt ℝ h z := hh_diff.differentiableAt
    have hop := opNorm_le_sum_apply_single (n := n) (fderiv ℝ h z)
    have hsingle :
        ∀ j : Fin n, ‖fderiv ℝ h z (Pi.single j (1 : ℝ))‖ = ‖gradient' h z j‖ := by
      intro j
      have := (gradient_eq_fderiv (n := n) (f := h) (y := z) j hz_diff)
      simpa [Real.norm_eq_abs] using congrArg (fun r : ℝ => ‖r‖) this.symm
    have hsum :
        (∑ j : Fin n, ‖fderiv ℝ h z (Pi.single j (1 : ℝ))‖) ≤
          (n : ℝ) * (|ouSigma s| * (C₂ * (1 + ‖ouPath (n := n) s x z‖ ^ m₂))) := by
      calc
        (∑ j : Fin n, ‖fderiv ℝ h z (Pi.single j (1 : ℝ))‖)
            = ∑ j : Fin n, ‖gradient' h z j‖ := by
                refine Finset.sum_congr rfl ?_
                intro j _
                simp only [hsingle j, norm_eq_abs]
        _ ≤ ∑ j : Fin n, |ouSigma s| * (C₂ * (1 + ‖ouPath (n := n) s x z‖ ^ m₂)) := by
                apply Finset.sum_le_sum
                intro j _
                exact hgrad_h z j
        _ = (n : ℝ) * (|ouSigma s| * (C₂ * (1 + ‖ouPath (n := n) s x z‖ ^ m₂))) := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hfderiv_le :
        ‖fderiv ℝ h z‖ ≤ (1 + (n : ℝ) * |ouSigma s| * C₂ * (1 + (2 : ℝ) ^ m₂ * ‖x‖ ^ m₂ + (2 : ℝ) ^ m₂)) *
          (1 + ‖z‖ ^ m₂) := by
      have h1 : 1 + ‖ouPath (n := n) s x z‖ ^ m₂ ≤
          (1 + (2 : ℝ) ^ m₂ * ‖x‖ ^ m₂ + (2 : ℝ) ^ m₂) * (1 + ‖z‖ ^ m₂) :=
        ouPath_one_add_rpow_bound s hs x z m₂ hm₂_nn
      have hzpow : 0 ≤ 1 + ‖z‖ ^ m₂ := one_add_norm_rpow_nonneg z m₂ hm₂_nn
      calc
        ‖fderiv ℝ h z‖
            ≤ (n : ℝ) * (|ouSigma s| * (C₂ * (1 + ‖ouPath (n := n) s x z‖ ^ m₂))) := by
                  exact hop.trans hsum
        _ ≤ (n : ℝ) * (|ouSigma s| * (C₂ * ((1 + (2 : ℝ) ^ m₂ * ‖x‖ ^ m₂ + (2 : ℝ) ^ m₂) * (1 + ‖z‖ ^ m₂)))) := by
                  gcongr
        _ ≤ (1 + (n : ℝ) * |ouSigma s| * C₂ * (1 + (2 : ℝ) ^ m₂ * ‖x‖ ^ m₂ + (2 : ℝ) ^ m₂)) *
              (1 + ‖z‖ ^ m₂) := by
                  nlinarith [hzpow]
    simpa only [mul_assoc, ge_iff_le] using hfderiv_le

/-- Gaussian integration by parts along the OU path: for `s ≥ 0` and `g` of class `C²` whose
gradient and Hessian entries have polynomial growth,
`∫ zᵢ * ∂ᵢ g(ouPath s x z) dγ(z) = σ(s) * ∫ ∂ᵢ∂ᵢ g(ouPath s x z) dγ(z)`. -/

lemma gaussianIBP_affine_grad_of_contDiff2
    (s : ℝ) (x : Fin n → ℝ)
    (g : (Fin n → ℝ) → ℝ)
    (hs : 0 ≤ s)
    (hg : ContDiff ℝ 2 g)
    (hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' g y i‖ ≤ C * (1 + ‖y‖ ^ m))
    (hg_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖gradient' (fun z => gradient' g z i) y j‖ ≤ C * (1 + ‖y‖ ^ m))
    (i : Fin n) :
    let γn : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    ∫ z, z i * gradient' g (ouPath (n := n) s x z) i ∂γn =
      (ouSigma s) * ∫ z, gradient' (fun y => gradient' g y i) (ouPath (n := n) s x z) i ∂γn := by
  classical
  intro γn
  -- Apply Gaussian IBP to the scalar function `h(z) = ∂ᵢ g(ouPath s x z)`.
  let h : (Fin n → ℝ) → ℝ := fun z => gradient' g (ouPath (n := n) s x z) i

  have hgi_c1 : ContDiff ℝ 1 (fun y : Fin n → ℝ => gradient' g y i) :=
    contDiff_one_gradient_component i hg
  have hg1 : Differentiable ℝ (fun y : Fin n → ℝ => gradient' g y i) :=
    (hgi_c1.differentiable (by simp : (1 : WithTop ℕ∞) ≠ 0))
  have hh_diff : Differentiable ℝ h := hg1.comp (differentiable_ouPath s x)

  obtain ⟨C₁, m₁, hC₁_pos, hm₁_nn, hgrad_bound⟩ := hg_grad_growth
  have hh_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ z, ‖h z‖ ≤ C * (1 + ‖z‖ ^ m) :=
    polynomial_growth_gradient_comp_ouPath s x i g hs C₁ m₁ hC₁_pos hm₁_nn hgrad_bound

  obtain ⟨C₂, m₂, hC₂_pos, hm₂_nn, hhess_bound⟩ := hg_hess_growth
  -- Chain rule: the partial derivatives of `h` are `σ(s)` times Hessian entries of `g`.
  have hgrad_h :
      ∀ z j, ‖gradient' h z j‖ ≤ |ouSigma s| * (C₂ * (1 + ‖ouPath (n := n) s x z‖ ^ m₂)) := by
    intro z j
    have hz_diff : DifferentiableAt ℝ h z := hh_diff.differentiableAt
    have hgi_diff_at : DifferentiableAt ℝ (fun y : Fin n → ℝ => gradient' g y i) (ouPath (n := n) s x z) :=
      hg1 (ouPath (n := n) s x z)
    have hpath :
        HasFDerivAt (fun w : Fin n → ℝ => ouPath (n := n) s x w)
          (ouSigma s • (1 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) z :=
      hasFDerivAt_ouPath (n := n) s x z
    have hcomp :
        HasFDerivAt (fun w : Fin n → ℝ => (fun y : Fin n → ℝ => gradient' g y i) (ouPath (n := n) s x w))
          ((fderiv ℝ (fun y : Fin n → ℝ => gradient' g y i) (ouPath (n := n) s x z)).comp
            (ouSigma s • (1 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)))) z :=
      hgi_diff_at.hasFDerivAt.comp z hpath
    have hfderiv_eq :
        fderiv ℝ h z =
          (fderiv ℝ (fun y : Fin n → ℝ => gradient' g y i) (ouPath (n := n) s x z)).comp
            (ouSigma s • (1 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) :=
      hcomp.fderiv
    have hfj :
        fderiv ℝ h z (Pi.single j 1) =
          ouSigma s * gradient' (fun y : Fin n → ℝ => gradient' g y i) (ouPath (n := n) s x z) j := by
      have hgi_diff : DifferentiableAt ℝ (fun y : Fin n → ℝ => gradient' g y i) (ouPath (n := n) s x z) :=
        (hgi_c1.contDiffAt.differentiableAt (by simp : (1 : WithTop ℕ∞) ≠ 0))
      have hgi_grad :
          fderiv ℝ (fun y : Fin n → ℝ => gradient' g y i) (ouPath (n := n) s x z) (Pi.single j 1) =
            gradient' (fun y : Fin n → ℝ => gradient' g y i) (ouPath (n := n) s x z) j :=
        (gradient_eq_fderiv (n := n) (f := fun y : Fin n → ℝ => gradient' g y i)
            (y := ouPath (n := n) s x z) j hgi_diff).symm
      simp only [hfderiv_eq, hgi_grad, ContinuousLinearMap.comp_apply,
        smul_apply, one_apply_eq_self, ContinuousLinearMap.map_smul, smul_eq_mul]
    have hbound :
        ‖gradient' (fun y : Fin n → ℝ => gradient' g y i) (ouPath (n := n) s x z) j‖ ≤
          C₂ * (1 + ‖ouPath (n := n) s x z‖ ^ m₂) :=
      hhess_bound i j (ouPath (n := n) s x z)
    have hgrad_eq : gradient' h z j = fderiv ℝ h z (Pi.single j 1) :=
      gradient_eq_fderiv (n := n) (f := h) (y := z) j hz_diff
    rw [hgrad_eq, hfj, norm_mul, Real.norm_eq_abs]
    gcongr
  have hh_fderiv_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ z, ‖fderiv ℝ h z‖ ≤ C * (1 + ‖z‖ ^ m) :=
    polynomial_growth_fderiv_gradient_comp_ouPath s x h hs hh_diff C₂ m₂ hC₂_pos hm₂_nn hgrad_h

  have hibp := gaussianIBP_poly (n := n) (g := h) i hh_diff hh_growth hh_fderiv_growth
  have hgrad_h_i := gradient_gradient_comp_ouPath' s x i g hgi_c1 hh_diff
  have hibp' :
      (∫ z, z i * h z ∂γn) = ∫ z, gradient' h z i ∂γn := by
    simpa [h, γn] using hibp
  calc
    (∫ z, z i * h z ∂γn) = ∫ z, gradient' h z i ∂γn := hibp'
    _ = ∫ z, (ouSigma s) * gradient' (fun y => gradient' g y i) (ouPath (n := n) s x z) i ∂γn := by
      refine MeasureTheory.integral_congr_ae ?_
      refine ae_of_all _ (fun z => ?_)
      have hz :
          gradient' h z i =
            (ouSigma s) * gradient' (fun y => gradient' g y i) (ouPath (n := n) s x z) i := by
        simpa only [h] using congrArg (fun f => f z) hgrad_h_i
      simp only [hz]
    _ = (ouSigma s) * ∫ z, gradient' (fun y => gradient' g y i) (ouPath (n := n) s x z) i ∂γn := by
      simpa only using
        (MeasureTheory.integral_const_mul (ouSigma s)
          (fun z => gradient' (fun y => gradient' g y i) (ouPath (n := n) s x z) i) (μ := γn))

end ChainRuleIBP

section Derivative

variable {n : ℕ}

/-!
### Lemmas toward the derivative hypothesis

The derivative hypothesis `h_deriv` of `ornsteinUhlenbeck'_comparison_subsolution_of_hasDerivAt`
can be verified in five steps:
1. write `ornsteinUhlenbeck'` as a Gaussian integral along `ouPath`
   (`ornsteinUhlenbeck'_eq_integral_ouPath`);
2. dominate the integrand and its derivative locally uniformly in time;
3. differentiate `r ↦ F (t-r) (ouPath r x z)` pointwise in `z` (`hasDerivAt_comp_ouPath`,
   `hasDerivAt_timeShift_apply`);
4. differentiate under the integral sign (`hasDerivAt_gaussianIntegral_of_polynomial_growth`);
5. rewrite the kernel-derivative term by Gaussian integration by parts as
   `P_r (ouGenerator (F (t-r)))`
   (`integral_fderiv_comp_ouPathDeriv_eq_ornsteinUhlenbeck'_ouGenerator`).

This section proves the lemmas for steps 1, 2, 3 and 5.
-/

lemma ornsteinUhlenbeck'_eq_integral_ouPath (t : ℝ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    let γn : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    ornsteinUhlenbeck' n t f x = ∫ z : Fin n → ℝ, f (ouPath (n := n) t x z) ∂γn := by
  intro γn
  -- Expand definitions; `ouPath` matches the Mehler kernel in `gaussianNoiseOp` with `ρ = exp(-t)`.
  unfold ornsteinUhlenbeck' gaussianNoiseOp
  have hρ2 : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
    simp [pow_two, ← Real.exp_add]
    ring_nf
  simp [γn]
  have hsigma : Real.sqrt (1 - Real.exp (-t) ^ 2) = ouSigma t := by
    simp [ouSigma, hρ2]
  congr 1
  ext z
  have hz : (fun i => Real.exp (-t) * x i + ouSigma t * z i) = ouPath (n := n) t x z := by
    ext i
    simp [ouPath, ouRho]
  simp [hz, hsigma]

  lemma hasDerivAt_timeShift {F : ℝ → ℝ} {t s F' : ℝ}
      (h : HasDerivAt F F' (t - s)) :
      HasDerivAt (fun r : ℝ => F (t - r)) (-F') s := by
    have hinner : HasDerivAt (fun r : ℝ => t - r) (-1) s := by
      change HasDerivAt ((fun _ : ℝ => t) - id) (-1) s
      simpa using (hasDerivAt_const (c := t) s).sub (hasDerivAt_id s)
    change HasDerivAt (F ∘ fun r : ℝ => t - r) (-F') s
    simpa [mul_comm] using h.comp s hinner

lemma hasDerivAt_timeShift_apply
    (t : ℝ) (F dF : ℝ → (Fin n → ℝ) → ℝ) {s : ℝ} (x : Fin n → ℝ)
    (hs : s ∈ Set.Ioo (0 : ℝ) t)
    (h_time_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) t, ∀ y, HasDerivAt (fun r => F r y) (dF u y) u) :
    HasDerivAt (fun r : ℝ => F (t - r) x) (-dF (t - s) x) s := by
  have h1 : t - s ∈ Set.Ioo (0 : ℝ) t := Ioo_sub_mem_Ioo hs
  have hF : HasDerivAt (fun u : ℝ => F u x) (dF (t - s) x) (t - s) := h_time_deriv (t - s) h1 x
  simpa using hasDerivAt_timeShift (t := t) (s := s) (F := fun u => F u x) (F' := dF (t - s) x) hF

lemma integrable_bound_comp_ouPath_of_uniform_polynomial_growth
    (t : ℝ) (x : Fin n → ℝ)
    (F : ℝ → (Fin n → ℝ) → ℝ)
    (hF_cont : ∀ u ∈ Set.Icc (0 : ℝ) t, Continuous (F u))
    {C m : ℝ} (hC : 0 < C) (hm : 0 ≤ m)
    (hF_bound : ∀ u ∈ Set.Icc (0 : ℝ) t, ∀ y, ‖F u y‖ ≤ C * (1 + ‖y‖ ^ m)) :
    let γn : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    ∀ s ∈ Set.Icc (0 : ℝ) t,
      Integrable (fun z : Fin n → ℝ => F (t - s) (ouPath (n := n) s x z)) γn := by
  intro γn s hs
  have hs0 : 0 ≤ s := hs.1
  have hts : t - s ∈ Set.Icc (0 : ℝ) t := Icc_sub_mem_Icc hs
  exact integrable_comp_ouPath_of_polynomial_growth (n := n) (s := s) hs0 (x := x)
    (g := F (t - s)) (hg_cont := hF_cont (t - s) hts) (C := C) (m := m)
    hC hm (hF_bound (t - s) hts)

/-!
### Balls around a point `s ∈ (0,t)`

These give a single domination bound on `Metric.ball s ε`, as required by
`hasDerivAt_gaussianIntegral_of_polynomial_growth`.
-/

lemma exists_ball_subset_Ioo {t s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) t) :
    ∃ ε, 0 < ε ∧ Metric.ball s ε ⊆ Set.Ioo (0 : ℝ) t :=
  ⟨min (s / 2) ((t - s) / 2), Ioo_ball_radius_pos hs, Ioo_ball_subset_Ioo hs⟩

lemma exists_ouSigma_half_le_on_ball {s : ℝ} (hs : 0 < s) :
    ∃ ε, 0 < ε ∧ ∀ r ∈ Metric.ball s ε, ouSigma s / 2 ≤ ouSigma r := by
  have hsσ : 0 < ouSigma s := ouSigma_pos (t := s) hs
  have hcont : ContinuousAt (fun r : ℝ => ouSigma r) s := by
      have hexp : Continuous fun r : ℝ => Real.exp (-2 * r) := by continuity
      have harg : Continuous fun r : ℝ => 1 - Real.exp (-2 * r) := continuous_const.sub hexp
      change ContinuousAt ((fun x : ℝ => Real.sqrt x) ∘ fun r : ℝ => 1 - Real.exp (-2 * r)) s
      exact (Real.continuous_sqrt.comp harg).continuousAt
  have habs_cont : ContinuousAt (fun r : ℝ => |ouSigma r - ouSigma s|) s :=
    (hcont.sub continuousAt_const).abs
  have hnhds : {r : ℝ | |ouSigma r - ouSigma s| < ouSigma s / 2} ∈ nhds s := by
    have hIio : Set.Iio (ouSigma s / 2) ∈ nhds (0 : ℝ) :=
      Iio_mem_nhds (half_pos hsσ)
    have : {r : ℝ | |ouSigma r - ouSigma s| < ouSigma s / 2} =
        (fun r : ℝ => |ouSigma r - ouSigma s|) ⁻¹' Set.Iio (ouSigma s / 2) := by
      rfl
    simpa [this] using habs_cont.preimage_mem_nhds (by simpa using hIio)
  rcases Metric.mem_nhds_iff.1 hnhds with ⟨ε, hεpos, hε⟩
  refine ⟨ε, hεpos, ?_⟩
  intro r hr
  have hlt : |ouSigma r - ouSigma s| < ouSigma s / 2 := hε hr
  have : ouSigma s - ouSigma s / 2 < ouSigma r := by
    have h := abs_lt.1 hlt
    linarith
  have : ouSigma s / 2 ≤ ouSigma r := by
    have : ouSigma s - ouSigma s / 2 ≤ ouSigma r := le_of_lt this
    linarith
  exact this

lemma norm_ouPathDeriv_le_of_mem_ball {t s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) t)
    {ε : ℝ} (hε : Metric.ball s ε ⊆ Set.Ioo (0 : ℝ) t)
    (hσ : ∀ r ∈ Metric.ball s ε, ouSigma s / 2 ≤ ouSigma r)
    (x z : Fin n → ℝ) :
    ∀ r ∈ Metric.ball s ε, ‖ouPathDeriv (n := n) r x z‖ ≤ ‖x‖ + (2 / ouSigma s) * ‖z‖ := by
  intro r hr
  have hr0 : 0 < r := (hε hr).1
  have hσr : ouSigma s / 2 ≤ ouSigma r := hσ r hr
  have hσs : 0 < ouSigma s := ouSigma_pos (t := s) hs.1
  have hσr_pos : 0 < ouSigma r := lt_of_lt_of_le (half_pos hσs) hσr
  have hρ' : |ouRho r| ≤ 1 := by
    have : 0 < ouRho r := ouRho_pos r
    have hle : ouRho r ≤ 1 := by
      have : -r ≤ 0 := by linarith [le_of_lt hr0]
      simpa [ouRho] using (Real.exp_le_one_iff.mpr this)
    simpa [abs_of_pos this] using hle
  have hcoeff :
      ‖Real.exp (-2 * r) / ouSigma r‖ ≤ 2 / ouSigma s := by
    have hexp : Real.exp (-2 * r) ≤ 1 := by
      have : -2 * r ≤ 0 := by linarith [le_of_lt hr0]
      simpa using (Real.exp_le_one_iff.mpr this)
    have hinv : 1 / ouSigma r ≤ 2 / ouSigma s := by
      have hspos : 0 < ouSigma s / 2 := half_pos hσs
      have := one_div_le_one_div_of_le hspos hσr
      simpa [div_eq_mul_inv, one_div, mul_assoc, mul_left_comm, mul_comm] using this
    have hnonneg : 0 ≤ Real.exp (-2 * r) / ouSigma r :=
      div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hσr_pos)
    have hnorm : ‖Real.exp (-2 * r) / ouSigma r‖ = Real.exp (-2 * r) / ouSigma r := by
      simpa using Real.norm_of_nonneg hnonneg
    rw [hnorm, div_eq_mul_inv]
    have : Real.exp (-2 * r) * (1 / ouSigma r) ≤ 1 * (2 / ouSigma s) := by
      gcongr
    simpa using this
  -- Triangle inequality and `‖a • x‖ = ‖a‖ ‖x‖`.
  have hderiv : ouPathDeriv (n := n) r x z =
      (-ouRho r) • x + (Real.exp (-2 * r) / ouSigma r) • z := by
    simp [ouPathDeriv_eq]
  calc
    ‖ouPathDeriv (n := n) r x z‖
        = ‖(-ouRho r) • x + (Real.exp (-2 * r) / ouSigma r) • z‖ := by simp [hderiv]
    _ ≤ ‖(-ouRho r) • x‖ + ‖(Real.exp (-2 * r) / ouSigma r) • z‖ := norm_add_le _ _
    _ = ‖(-ouRho r)‖ * ‖x‖ + ‖Real.exp (-2 * r) / ouSigma r‖ * ‖z‖ := by
          simp [norm_smul, mul_comm]
    _ ≤ 1 * ‖x‖ + (2 / ouSigma s) * ‖z‖ := by
          have hρnorm : ‖-ouRho r‖ ≤ 1 := by
            simpa [Real.norm_eq_abs, abs_neg] using hρ'
          gcongr
    _ = ‖x‖ + (2 / ouSigma s) * ‖z‖ := by ring

lemma fderiv_apply_ouPathDeriv_eq_sum
    (g : (Fin n → ℝ) → ℝ) (hg : ContDiff ℝ 1 g)
    (s : ℝ) (x z : Fin n → ℝ) :
    (fderiv ℝ g (ouPath (n := n) s x z)) (ouPathDeriv (n := n) s x z) =
      ∑ i : Fin n, gradient' g (ouPath (n := n) s x z) i * (ouPathDeriv (n := n) s x z i) := by
  simp [inner_gradient'_eq_fderiv g hg (ouPath (n := n) s x z) (ouPathDeriv (n := n) s x z)]

/-!
### Kernel-derivative term as `P_s (ouGenerator g)`

Differentiating `s ↦ ∫ g(ouPath s x z) dγ(z)` under the integral sign gives the integrand
`(fderiv g (ouPath s x z)) (ouPathDeriv s x z)`. The main result of this section,
`integral_fderiv_comp_ouPathDeriv_eq_ornsteinUhlenbeck'_ouGenerator`, shows that its integral is
`ornsteinUhlenbeck' n s (ouGenerator g) x = P_s(Lg)(x)`. This is the step that expresses the
derivative of `h(s) := P_s(F(t-s))(x)` as `P_s(L F(t-s) - ∂ₜF(t-s))(x)`.
-/

/-- `∫ (c f + d g) = c ∫ f + d ∫ g` for integrable `c f` and `d g`. -/
lemma integral_add_const_mul_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} {c d : ℝ}
    (hcf : Integrable (fun x => c * f x) μ) (hdg : Integrable (fun x => d * g x) μ) :
    ∫ x, c * f x + d * g x ∂μ = c * ∫ x, f x ∂μ + d * ∫ x, g x ∂μ := by
  have h1 : ∫ x, c * f x ∂μ = c * ∫ x, f x ∂μ := MeasureTheory.integral_const_mul c f
  have h2 : ∫ x, d * g x ∂μ = d * ∫ x, g x ∂μ := MeasureTheory.integral_const_mul d g
  rw [MeasureTheory.integral_add hcf hdg, h1, h2]

/-- Swap integral and finite sum for differences: `∫ ∑ᵢ (aᵢ - bᵢ) = ∑ᵢ ∫ aᵢ - ∑ᵢ ∫ bᵢ`. -/
lemma integral_finsetSum_sub {α : Type*} {n : ℕ} [MeasurableSpace α] {μ : Measure α}
    {f g : Fin n → α → ℝ}
    (hf : ∀ i, Integrable (f i) μ) (hg : ∀ i, Integrable (g i) μ) :
    ∫ x, ∑ i : Fin n, (f i x - g i x) ∂μ =
      (∑ i : Fin n, ∫ x, f i x ∂μ) - (∑ i : Fin n, ∫ x, g i x ∂μ) := by
  have hint : ∀ i, Integrable (fun x => f i x - g i x) μ := fun i => (hf i).sub (hg i)
  calc ∫ x, ∑ i : Fin n, (f i x - g i x) ∂μ
      = ∑ i : Fin n, ∫ x, (f i x - g i x) ∂μ := by
          simpa using MeasureTheory.integral_finsetSum Finset.univ
            (f := fun i x => f i x - g i x) (fun i _ => hint i)
    _ = ∑ i : Fin n, ((∫ x, f i x ∂μ) - (∫ x, g i x ∂μ)) := by
          refine Finset.sum_congr rfl ?_
          intro i _
          exact MeasureTheory.integral_sub (hf i) (hg i)
    _ = (∑ i : Fin n, ∫ x, f i x ∂μ) - (∑ i : Fin n, ∫ x, g i x ∂μ) := by
          simp [Finset.sum_sub_distrib]

/-- Integral of `c * f + (d * zᵢ) * g` equals `c * ∫f + d * ∫(zᵢ * g)`. -/
lemma integral_add_const_mul_coord_mul_eq {n : ℕ} {μ : Measure (Fin n → ℝ)}
    {f g : (Fin n → ℝ) → ℝ} {c d : ℝ} {i : Fin n}
    (hcf : Integrable (fun z => c * f z) μ)
    (hdg : Integrable (fun z => (d * z i) * g z) μ) :
    ∫ z, c * f z + (d * z i) * g z ∂μ = c * ∫ z, f z ∂μ + d * ∫ z, z i * g z ∂μ := by
  have h1 : ∫ z, c * f z ∂μ = c * ∫ z, f z ∂μ := MeasureTheory.integral_const_mul c f
  have hreorder : (fun z : Fin n → ℝ => (d * z i) * g z) = fun z => d * (z i * g z) := by
    funext z; ring
  have hdg' : Integrable (fun z => d * (z i * g z)) μ := by simpa [hreorder] using hdg
  have h2 : ∫ z, (d * z i) * g z ∂μ = d * ∫ z, z i * g z ∂μ := by
    calc ∫ z, (d * z i) * g z ∂μ = ∫ z, d * (z i * g z) ∂μ := by simp [hreorder]
      _ = d * ∫ z, z i * g z ∂μ := MeasureTheory.integral_const_mul d _
  rw [MeasureTheory.integral_add hcf hdg, h1, h2]

/-- The algebraic rearrangement `a - ρ*b - (1-ρ²)*a = ρ²*a + (-ρ)*b`. -/
lemma sum_sub_rho_sub_one_minus_rho_sq {a b ρ : ℝ} :
    a - ρ * b - (1 - ρ ^ 2) * a = ρ ^ 2 * a + (-ρ) * b := by ring

/-- Diagonal Hessian components are continuous for C² functions.
For `g : (Fin n → ℝ) → ℝ` with `ContDiff ℝ 2 g`, the map `y ↦ ∂ᵢ(∂ᵢ g)(y)` is continuous. -/
lemma continuous_hessDiag {n : ℕ} {g : (Fin n → ℝ) → ℝ} (i : Fin n) (hg : ContDiff ℝ 2 g) :
    Continuous fun y : Fin n → ℝ => gradient' (fun y => gradient' g y i) y i := by
  let e_i : Fin n → ℝ := Pi.single i (1 : ℝ)
  have hgi_c1 : ContDiff ℝ 1 (fun y : Fin n → ℝ => gradient' g y i) :=
    contDiff_one_gradient_component (n := n) (i := i) hg
  have hfderiv_cont : Continuous (fderiv ℝ (fun y : Fin n → ℝ => gradient' g y i)) :=
    hgi_c1.continuous_fderiv (by simp)
  have hcont' :
      Continuous fun y : Fin n → ℝ =>
        (fderiv ℝ (fun y : Fin n → ℝ => gradient' g y i) y) e_i :=
    hfderiv_cont.clm_apply continuous_const
  have h_eq2 :
      (fun y : Fin n → ℝ => gradient' (fun y => gradient' g y i) y i) =
        fun y => (fderiv ℝ (fun y : Fin n → ℝ => gradient' g y i) y) e_i := by
    ext y
    have hdiff : DifferentiableAt ℝ (fun y : Fin n → ℝ => gradient' g y i) y :=
      (hgi_c1.differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0)) y
    simpa [e_i] using (gradient_eq_fderiv (n := n) (f := fun y : Fin n → ℝ => gradient' g y i) (y := y) i hdiff)
  simpa [h_eq2] using hcont'

/-- Integrability of diagonal Hessian `gradient' (gradient' g _ i) (ouPath s x z) i`. -/
lemma integrable_hessDiag_comp_ouPath
    (s : ℝ) (hs : 0 ≤ s) (x : Fin n → ℝ) (i : Fin n)
    {g : (Fin n → ℝ) → ℝ} (hg : ContDiff ℝ 2 g)
    {C m : ℝ} (hC : 0 < C) (hm : 0 ≤ m)
    (hhess_bound : ∀ j k y, ‖gradient' (fun z => gradient' g z j) y k‖ ≤ C * (1 + ‖y‖ ^ m)) :
    let γn : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    Integrable (fun z : Fin n → ℝ => gradient' (fun y => gradient' g y i) (ouPath (n := n) s x z) i) γn := by
  intro γn
  exact integrable_comp_ouPath_of_polynomial_growth s hs x
    (continuous_hessDiag i hg) hC hm (fun y => hhess_bound i i y)

/-- The kernel-derivative term is `P_s(Lg)(x)`: for `s > 0` and `g` of class `C²` whose gradient
and Hessian entries have polynomial growth,
`∫ (fderiv g (ouPath s x z)) (ouPathDeriv s x z) dγ(z) = ornsteinUhlenbeck' n s (ouGenerator g) x`.

The proof expands the left side in coordinates, rewrites the `zᵢ ∂ᵢ g` terms by Gaussian
integration by parts (`gaussianIBP_affine_grad_of_contDiff2`) and uses
`σ(s)² = 1 - ρ(s)² = 1 - e^{-2s}`. -/
theorem integral_fderiv_comp_ouPathDeriv_eq_ornsteinUhlenbeck'_ouGenerator
    {n : ℕ} (s : ℝ) (hs : 0 < s) (x : Fin n → ℝ)
    (g : (Fin n → ℝ) → ℝ)
    (hg : ContDiff ℝ 2 g)
    (hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' g y i‖ ≤ C * (1 + ‖y‖ ^ m))
    (hg_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖gradient' (fun z => gradient' g z i) y j‖ ≤ C * (1 + ‖y‖ ^ m)) :
    let γn : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    ∫ z, (fderiv ℝ g (ouPath (n := n) s x z)) (ouPathDeriv (n := n) s x z) ∂γn =
      ornsteinUhlenbeck' n s (ouGenerator g) x := by
  classical
  intro γn
  have hs0 : 0 ≤ s := le_of_lt hs
  set ρ : ℝ := ouRho s
  set σ : ℝ := ouSigma s
  have hσ_pos : 0 < σ := by simpa [σ] using ouSigma_pos (t := s) hs
  have hσ_ne : σ ≠ 0 := ne_of_gt hσ_pos
  have hρ_sq : ρ ^ 2 = Real.exp (-2 * s) := by
    simpa [ρ] using (ouRho_sq (s := s))

  have hg1 : ContDiff ℝ 1 g :=
    hg.of_le (by
      -- Avoid `decide`: `≤` on `WithTop ℕ∞` is not computably decidable.
      simp)
  have hg2 : ContDiff ℝ 2 g := hg

  let Y : (Fin n → ℝ) → (Fin n → ℝ) := fun z => ouPath (n := n) s x z

  -- Gaussian IBP for the `z_i * ∂_i g` term (weak smoothness variant).
  have hibp :
      ∀ i : Fin n,
        ∫ z, z i * gradient' g (Y z) i ∂γn =
          (ouSigma s) * ∫ z, gradient' (fun y => gradient' g y i) (Y z) i ∂γn := by
    intro i
    simpa [Y, γn] using
      (gaussianIBP_affine_grad_of_contDiff2 (n := n) (s := s) (x := x) (g := g) hs0 hg
        hg_grad_growth hg_hess_growth i)

  have hY : ∀ z : Fin n → ℝ, Y z = ρ • x + σ • z := by
    intro z
    simp only [Y, ouPath_eq, ρ, σ, add_comm]

  have hOU :
      ornsteinUhlenbeck' n s (ouGenerator g) x =
        ∫ z : Fin n → ℝ, ouGenerator g (Y z) ∂γn := by
    simpa [γn, Y] using
      (ornsteinUhlenbeck'_eq_integral_ouPath (n := n) (t := s) (f := ouGenerator g) (x := x))

  -- Expand the LHS integral using the coordinate representation of `fderiv` in terms of `gradient`.
  have hLHS :
      ∫ z, (fderiv ℝ g (Y z)) (ouPathDeriv (n := n) s x z) ∂γn =
        (-ρ) * (∑ i : Fin n, x i * ∫ z, gradient' g (Y z) i ∂γn) +
        (Real.exp (-2 * s) / σ) * (∑ i : Fin n, ∫ z, z i * gradient' g (Y z) i ∂γn) := by
    have hsum :
        (fun z : Fin n → ℝ =>
          (fderiv ℝ g (Y z)) (ouPathDeriv (n := n) s x z)) =
          fun z : Fin n → ℝ =>
            ∑ i : Fin n, gradient' g (Y z) i * (ouPathDeriv (n := n) s x z i) := by
      funext z
      simpa [Y] using
        (fderiv_apply_ouPathDeriv_eq_sum (n := n) (g := g) hg1 s x z)
    have hsum' :
        ∀ z : Fin n → ℝ,
          (∑ i : Fin n, gradient' g (Y z) i * (ouPathDeriv (n := n) s x z i)) =
            (-ρ) * (∑ i : Fin n, x i * gradient' g (Y z) i) +
              (Real.exp (-2 * s) / σ) * (∑ i : Fin n, z i * gradient' g (Y z) i) := by
      intro z
      simp only [ouPathDeriv, mul_comm, mul_neg, mul_add, mul_left_comm, Finset.sum_add_distrib,
        Finset.sum_neg_distrib, Finset.mul_sum, mul_assoc, ρ, σ]
    calc
      ∫ z, (fderiv ℝ g (Y z)) (ouPathDeriv (n := n) s x z) ∂γn
          = ∫ z, ∑ i : Fin n, gradient' g (Y z) i * (ouPathDeriv (n := n) s x z i) ∂γn := by
              simp only [hsum]
      _ = ∫ z, (-ρ) * (∑ i : Fin n, x i * gradient' g (Y z) i) +
              (Real.exp (-2 * s) / σ) * (∑ i : Fin n, z i * gradient' g (Y z) i) ∂γn := by
              refine MeasureTheory.integral_congr_ae ?_
              refine ae_of_all _ ?_
              intro z
              simp only [hsum' z, neg_mul]
        _ = (-ρ) * (∑ i : Fin n, x i * ∫ z, gradient' g (Y z) i ∂γn) +
                (Real.exp (-2 * s) / σ) * (∑ i : Fin n, ∫ z, z i * gradient' g (Y z) i ∂γn) := by
                classical
                have hg_grad_growth' := hg_grad_growth
                rcases hg_grad_growth' with ⟨C, m, hC, hm, hgrad_bound⟩
                have hint_xgrad : ∀ i : Fin n, Integrable (fun z : Fin n → ℝ => x i * gradient' g (Y z) i) γn :=
                  fun i => by simpa [Y, mul_assoc] using
                    (integrable_gradient_comp_ouPath s hs0 x i hg2 hC hm hgrad_bound).const_mul (x i)
                have hint_zgrad : ∀ i : Fin n, Integrable (fun z : Fin n → ℝ => z i * gradient' g (Y z) i) γn :=
                  fun i => by simpa [Y] using integrable_coord_mul_gradient_comp_ouPath s hs0 x i hg2 hC hm hgrad_bound
                have hintA : Integrable (fun z : Fin n → ℝ => ∑ i : Fin n, x i * gradient' g (Y z) i) γn :=
                  MeasureTheory.integrable_finsetSum Finset.univ (fun i _ => hint_xgrad i)
                have hintB : Integrable (fun z : Fin n → ℝ => ∑ i : Fin n, z i * gradient' g (Y z) i) γn :=
                  MeasureTheory.integrable_finsetSum Finset.univ (fun i _ => hint_zgrad i)
                have hsumA :
                    (∫ z : Fin n → ℝ, ∑ i : Fin n, x i * gradient' g (Y z) i ∂γn) =
                      ∑ i : Fin n, x i * ∫ z : Fin n → ℝ, gradient' g (Y z) i ∂γn := by
                  classical
                  calc
                    (∫ z : Fin n → ℝ, ∑ i : Fin n, x i * gradient' g (Y z) i ∂γn) =
                        ∑ i : Fin n, ∫ z : Fin n → ℝ, x i * gradient' g (Y z) i ∂γn := by
                          simpa using
                            (MeasureTheory.integral_finsetSum (s := (Finset.univ : Finset (Fin n)))
                              (f := fun i z => x i * gradient' g (Y z) i) (μ := γn)
                              (hf := fun i _ => hint_xgrad i))
                    _ = ∑ i : Fin n, x i * ∫ z : Fin n → ℝ, gradient' g (Y z) i ∂γn := by
                          refine Finset.sum_congr rfl (fun i _ => ?_)
                          simpa using
                            (MeasureTheory.integral_const_mul (x i)
                              (fun z : Fin n → ℝ => gradient' g (Y z) i) (μ := γn))
                have hsumB :
                    (∫ z : Fin n → ℝ, ∑ i : Fin n, z i * gradient' g (Y z) i ∂γn) =
                      ∑ i : Fin n, ∫ z : Fin n → ℝ, z i * gradient' g (Y z) i ∂γn :=
                  MeasureTheory.integral_finsetSum _ (fun i _ => hint_zgrad i)
                have hint1 :
                    Integrable (fun z : Fin n → ℝ => (-ρ) * (∑ i : Fin n, x i * gradient' g (Y z) i)) γn :=
                  hintA.const_mul (-ρ)
                have hint2 :
                    Integrable (fun z : Fin n → ℝ =>
                      (Real.exp (-2 * s) / σ) * (∑ i : Fin n, z i * gradient' g (Y z) i)) γn :=
                  hintB.const_mul (Real.exp (-2 * s) / σ)
                calc
                  ∫ z,
                        (-ρ) * (∑ i : Fin n, x i * gradient' g (Y z) i) +
                          (Real.exp (-2 * s) / σ) * (∑ i : Fin n, z i * gradient' g (Y z) i) ∂γn
                      = (-ρ) * (∫ z : Fin n → ℝ, ∑ i : Fin n, x i * gradient' g (Y z) i ∂γn) +
                          (Real.exp (-2 * s) / σ) * (∫ z : Fin n → ℝ, ∑ i : Fin n, z i * gradient' g (Y z) i ∂γn) :=
                          integral_add_const_mul_eq hint1 hint2
                  _ = (-ρ) * (∑ i : Fin n, x i * ∫ z, gradient' g (Y z) i ∂γn) +
                          (Real.exp (-2 * s) / σ) * (∑ i : Fin n, ∫ z, z i * gradient' g (Y z) i ∂γn) := by
                          simp only [hsumA, neg_mul, mul_comm, mul_neg, hsumB]

  -- Use IBP to rewrite the `z_i * ∂_i g` term and cancel `σ`.
  have hLHS' :
      ∫ z, (fderiv ℝ g (Y z)) (ouPathDeriv (n := n) s x z) ∂γn =
        (-ρ) * (∑ i : Fin n, x i * ∫ z, gradient' g (Y z) i ∂γn) +
        (Real.exp (-2 * s)) * (∑ i : Fin n, ∫ z, gradient' (fun y => gradient' g y i) (Y z) i ∂γn) := by
    have :
        (Real.exp (-2 * s) / σ) * (∑ i : Fin n, ∫ z, z i * gradient' g (Y z) i ∂γn) =
          (Real.exp (-2 * s)) * (∑ i : Fin n, ∫ z, gradient' (fun y => gradient' g y i) (Y z) i ∂γn) := by
      have hsum2 :
          (∑ i : Fin n, ∫ z, z i * gradient' g (Y z) i ∂γn) =
            ∑ i : Fin n, (ouSigma s) * ∫ z, gradient' (fun y => gradient' g y i) (Y z) i ∂γn := by
        refine Finset.sum_congr rfl ?_
        intro i _
        simpa [mul_comm, mul_left_comm, mul_assoc] using (hibp i)
      calc
        (Real.exp (-2 * s) / σ) * (∑ i : Fin n, ∫ z, z i * gradient' g (Y z) i ∂γn)
            = (Real.exp (-2 * s) / σ) *
                (∑ i : Fin n, (ouSigma s) * ∫ z, gradient' (fun y => gradient' g y i) (Y z) i ∂γn) := by
                  simp only [neg_mul, hsum2]
        _ = (Real.exp (-2 * s)) *
              (∑ i : Fin n, ∫ z, gradient' (fun y => gradient' g y i) (Y z) i ∂γn) := by
              have hsumσ :
                  (∑ i : Fin n, (ouSigma s) * ∫ z, gradient' (fun y => gradient' g y i) (Y z) i ∂γn) =
                    (ouSigma s) * (∑ i : Fin n, ∫ z, gradient' (fun y => gradient' g y i) (Y z) i ∂γn) := by
                simp only [Finset.mul_sum]
              simp only [mul_comm, mul_neg, div_eq_mul_inv, hsumσ, mul_left_comm, mul_assoc, ne_eq,
                hσ_ne, not_false_eq_true, mul_inv_cancel_left₀, σ]
    simpa only [hLHS, neg_mul, add_right_inj]

  -- Expand the RHS integral and simplify using `ouSigma^2 = 1 - ρ^2` and the same IBP lemma.
  have hRHS' :
      ∫ z : Fin n → ℝ, ouGenerator g (Y z) ∂γn =
        (ρ ^ 2) * (∑ i : Fin n, ∫ z, gradient' (fun y => gradient' g y i) (Y z) i ∂γn) +
          (-ρ) * (∑ i : Fin n, x i * ∫ z, gradient' g (Y z) i ∂γn) := by
    have hgen :
        (fun z : Fin n → ℝ => ouGenerator g (Y z)) =
          fun z : Fin n → ℝ =>
            ∑ i : Fin n,
              (gradient' (fun y => gradient' g y i) (Y z) i - (Y z i) * gradient' g (Y z) i) := by
      funext z
      simp [ouGenerator, Gaussian.gradient_gradient_eq_iteratedFDeriv (n := n) (g := g) hg2 (Y z)]
    have hYcoord : ∀ z (i : Fin n), Y z i = ρ * x i + σ * z i := by
      intro z i
      have := congrArg (fun w : Fin n → ℝ => w i) (hY z)
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using this
    -- Integrability of the generator terms (needed for Bochner-integral linearity).
    have hg_grad_growth' := hg_grad_growth
    rcases hg_grad_growth' with ⟨Cg, mg, hCg, hmg, hgrad_bound⟩
    have hg_hess_growth' := hg_hess_growth
    rcases hg_hess_growth' with ⟨Ch, mh, hCh, hmh, hhess_bound⟩
    have hint_grad : ∀ i : Fin n, Integrable (fun z : Fin n → ℝ => gradient' g (Y z) i) γn :=
      fun i => by simpa [Y] using integrable_gradient_comp_ouPath s hs0 x i hg2 hCg hmg hgrad_bound
    have hint_zgrad : ∀ i : Fin n, Integrable (fun z : Fin n → ℝ => z i * gradient' g (Y z) i) γn :=
      fun i => by simpa [Y] using integrable_coord_mul_gradient_comp_ouPath s hs0 x i hg2 hCg hmg hgrad_bound
    have hint_hess :
        ∀ i : Fin n, Integrable (fun z : Fin n → ℝ => gradient' (fun y => gradient' g y i) (Y z) i) γn :=
      fun i => by simpa [Y] using integrable_hessDiag_comp_ouPath s hs0 x i hg2 hCh hmh hhess_bound
    have hint_Ygrad :
        ∀ i : Fin n, Integrable (fun z : Fin n → ℝ => (Y z i) * gradient' g (Y z) i) γn :=
      fun i => by simpa [Y] using integrable_ouPath_coord_mul_gradient_comp_ouPath s hs0 x i hg2 hCg hmg hgrad_bound
    calc
      ∫ z : Fin n → ℝ, ouGenerator g (Y z) ∂γn
          = ∫ z : Fin n → ℝ, ∑ i : Fin n,
              (gradient' (fun y => gradient' g y i) (Y z) i - (Y z i) * gradient' g (Y z) i) ∂γn := by
                simp only [hgen, Finset.sum_sub_distrib]
      _ = ∑ i : Fin n, ∫ z, gradient' (fun y => gradient' g y i) (Y z) i ∂γn -
            ∑ i : Fin n, ∫ z, (Y z i) * gradient' g (Y z) i ∂γn :=
                integral_finsetSum_sub hint_hess hint_Ygrad
      _ = ∑ i : Fin n, ∫ z, gradient' (fun y => gradient' g y i) (Y z) i ∂γn -
            ∑ i : Fin n, (ρ * x i) * ∫ z, gradient' g (Y z) i ∂γn -
            ∑ i : Fin n, σ * ∫ z, z i * gradient' g (Y z) i ∂γn := by
                classical
                have hterm :
                    (∑ i : Fin n, ∫ z : Fin n → ℝ, (Y z i) * gradient' g (Y z) i ∂γn) =
                      (∑ i : Fin n, (ρ * x i) * ∫ z : Fin n → ℝ, gradient' g (Y z) i ∂γn) +
                        (∑ i : Fin n, σ * ∫ z : Fin n → ℝ, z i * gradient' g (Y z) i ∂γn) := by
                  have hsplit (i : Fin n) :
                      (∫ z : Fin n → ℝ, (Y z i) * gradient' g (Y z) i ∂γn) =
                        (ρ * x i) * (∫ z : Fin n → ℝ, gradient' g (Y z) i ∂γn) +
                          σ * (∫ z : Fin n → ℝ, z i * gradient' g (Y z) i ∂γn) := by
                    have h1 : Integrable (fun z => (ρ * x i) * gradient' g (Y z) i) γn :=
                      (hint_grad i).const_mul (ρ * x i)
                    have h2 : Integrable (fun z => (σ * z i) * gradient' g (Y z) i) γn := by
                      simpa [mul_assoc, mul_left_comm, mul_comm] using (hint_zgrad i).const_mul σ
                    have hEq : (fun z => (Y z i) * gradient' g (Y z) i) =
                        fun z => (ρ * x i) * gradient' g (Y z) i + (σ * z i) * gradient' g (Y z) i := by
                      funext z; simp [hYcoord, mul_add, mul_left_comm, mul_comm]
                    simp only [hEq]
                    exact integral_add_const_mul_coord_mul_eq h1 h2
                  calc
                    (∑ i : Fin n, ∫ z : Fin n → ℝ, (Y z i) * gradient' g (Y z) i ∂γn)
                        = ∑ i : Fin n,
                            ((ρ * x i) * ∫ z : Fin n → ℝ, gradient' g (Y z) i ∂γn +
                              σ * ∫ z : Fin n → ℝ, z i * gradient' g (Y z) i ∂γn) := by
                              refine Finset.sum_congr rfl ?_
                              intro i hi
                              simpa using hsplit i
                    _ = (∑ i : Fin n, (ρ * x i) * ∫ z : Fin n → ℝ, gradient' g (Y z) i ∂γn) +
                          (∑ i : Fin n, σ * ∫ z : Fin n → ℝ, z i * gradient' g (Y z) i ∂γn) := by
                          simp [Finset.sum_add_distrib]
                have :
                    (∑ i : Fin n, ∫ z, gradient' (fun y => gradient' g y i) (Y z) i ∂γn -
                        ∑ i : Fin n, ∫ z, (Y z i) * gradient' g (Y z) i ∂γn) =
                      (∑ i : Fin n, ∫ z, gradient' (fun y => gradient' g y i) (Y z) i ∂γn -
                        (∑ i : Fin n, (ρ * x i) * ∫ z, gradient' g (Y z) i ∂γn) -
                        (∑ i : Fin n, σ * ∫ z, z i * gradient' g (Y z) i ∂γn)) := by
                  simp [hterm, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
                simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
      _ = ∑ i : Fin n, ∫ z, gradient' (fun y => gradient' g y i) (Y z) i ∂γn -
            ∑ i : Fin n, (ρ * x i) * ∫ z, gradient' g (Y z) i ∂γn -
            ∑ i : Fin n, (σ * (ouSigma s)) * ∫ z, gradient' (fun y => gradient' g y i) (Y z) i ∂γn := by
                -- Gaussian integration by parts for `∫ zᵢ ∂ᵢ g`.
                have hsumσ :
                    (∑ i : Fin n, σ * ∫ z, z i * gradient' g (Y z) i ∂γn) =
                      ∑ i : Fin n, σ * (ouSigma s) * ∫ z, gradient' (fun y => gradient' g y i) (Y z) i ∂γn := by
                  refine Finset.sum_congr rfl ?_
                  intro i _
                  have hi := hibp i
                  simpa only [mul_assoc, mul_eq_mul_left_iff] using congrArg (fun r => σ * r) hi
                rw [hsumσ]
      _ = (ρ ^ 2) * (∑ i : Fin n, ∫ z, gradient' (fun y => gradient' g y i) (Y z) i ∂γn) +
            (-ρ) * (∑ i : Fin n, x i * ∫ z, gradient' g (Y z) i ∂γn) := by
                -- Use `σ^2 = 1 - ρ^2` and rearrange.
                classical
                have hσ_sq : σ ^ 2 = 1 - ρ ^ 2 := by
                  simpa [ρ, σ] using ouSigma_sq_of_nonneg (s := s) hs0
                have hσσ : σ * (ouSigma s) = σ ^ 2 := by
                  simp only [pow_two, σ]
                have hcoef : σ * (ouSigma s) = 1 - ρ ^ 2 := by
                  exact hσσ.trans hσ_sq
                let A : Fin n → ℝ :=
                  fun i => ∫ z, gradient' (fun y => gradient' g y i) (Y z) i ∂γn
                let B : Fin n → ℝ := fun i => ∫ z, gradient' g (Y z) i ∂γn
                have hsumA :
                    (∑ i : Fin n, (1 - ρ ^ 2) * A i) =
                      (1 - ρ ^ 2) * (∑ i : Fin n, A i) := by
                  simp [Finset.mul_sum]
                have hsumB :
                    (∑ i : Fin n, (ρ * x i) * B i) = ρ * (∑ i : Fin n, x i * B i) := by
                  have :
                      (∑ i : Fin n, ρ * (x i * B i)) = ρ * (∑ i : Fin n, x i * B i) := by
                    simp [Finset.mul_sum]
                  simpa [mul_assoc, mul_left_comm, mul_comm] using this
                have hsumAσ :
                    (∑ i : Fin n, (σ * (ouSigma s)) * A i) = (1 - ρ ^ 2) * (∑ i : Fin n, A i) := by
                  simp only [hcoef]; simp [Finset.mul_sum]
                have hsumBρ :
                    (∑ i : Fin n, (ρ * x i) * B i) = ρ * (∑ i : Fin n, x i * B i) := by
                  simpa [mul_assoc, mul_left_comm, mul_comm] using hsumB
                have : (∑ i : Fin n, A i) - (∑ i : Fin n, (ρ * x i) * B i) -
                      (∑ i : Fin n, (σ * (ouSigma s)) * A i)
                      = (ρ ^ 2) * (∑ i : Fin n, A i) + (-ρ) * (∑ i : Fin n, x i * B i) := by
                  rw [hsumAσ, hsumBρ]
                  exact sum_sub_rho_sub_one_minus_rho_sq
                simpa [A, B] using this

  -- Use `ρ^2 = exp(-2s)` to match the `hLHS'` expression.
  have hRHS'' :
      ∫ z : Fin n → ℝ, ouGenerator g (Y z) ∂γn =
        (Real.exp (-2 * s)) * (∑ i : Fin n, ∫ z, gradient' (fun y => gradient' g y i) (Y z) i ∂γn) +
          (-ρ) * (∑ i : Fin n, x i * ∫ z, gradient' g (Y z) i ∂γn) := by
    simp only [← hρ_sq] at hRHS' ⊢
    exact hRHS'

  calc
    ∫ z, (fderiv ℝ g (Y z)) (ouPathDeriv (n := n) s x z) ∂γn
        = (-ρ) * (∑ i : Fin n, x i * ∫ z, gradient' g (Y z) i ∂γn) +
            (Real.exp (-2 * s)) * (∑ i : Fin n, ∫ z, gradient' (fun y => gradient' g y i) (Y z) i ∂γn) := hLHS'
    _ = ∫ z : Fin n → ℝ, ouGenerator g (Y z) ∂γn := by
              rw [hRHS'']; ring
    _ = ornsteinUhlenbeck' n s (ouGenerator g) x := by
              simp only [hOU]

/-!
## Comparison conditional on the time-derivative identity
-/

/-- Pointwise comparison for the OU semigroup, conditional on the time-derivative identity.

Let `t > 0` and `h(s) := ornsteinUhlenbeck' n s (F (t - s)) x`. Assume that `F t` is Gaussian
integrable, that `h` is continuous on `[0,t]`, that for `s ∈ (0,t)`

`h'(s) = ornsteinUhlenbeck' n s (fun y => ouGenerator (F (t - s)) y - dF (t - s) y) x`

(`h_deriv`), and that `F` is a subsolution: `dF s y ≤ ouGenerator (F s) y` for `s ∈ (0,t)`. Then
`F t x ≤ ornsteinUhlenbeck' n t (F 0) x`.

Here `dF` stands for `∂ₛF`; it enters only through `h_deriv` and `h_subsol`. The identity
`h_deriv` combines `∂ₛ P_s f = P_s (L f)` with the chain rule for `F (t - s)`; this theorem takes
it as a hypothesis, and the lemmas above supply its ingredients. The proof:
`h' ≥ 0` on `(0,t)`, so `h` is monotone on `[0,t]`, and `h 0 = F t x`,
`h t = ornsteinUhlenbeck' n t (F 0) x`. -/

theorem ornsteinUhlenbeck'_comparison_subsolution_of_hasDerivAt
    (t : ℝ) (ht : 0 < t)
    (F dF : ℝ → (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ)
    (hFt_int :
      let γn : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
      Integrable (F t) γn)
    (h_cont :
      ContinuousOn (fun s : ℝ => ornsteinUhlenbeck' n s (F (t - s)) x) (Set.Icc (0 : ℝ) t))
    (h_deriv :
      ∀ s ∈ Set.Ioo (0 : ℝ) t,
        HasDerivAt (fun r => ornsteinUhlenbeck' n r (F (t - r)) x)
          (ornsteinUhlenbeck' n s (fun y => ouGenerator (F (t - s)) y - dF (t - s) y) x) s)
    (h_subsol : ∀ s ∈ Set.Ioo (0 : ℝ) t, ∀ y, dF s y ≤ ouGenerator (F s) y) :
    F t x ≤ ornsteinUhlenbeck' n t (F 0) x := by
  classical
  let γn : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have hFt_int' : Integrable (F t) γn := by simpa [γn] using hFt_int
  let h : ℝ → ℝ := fun s => ornsteinUhlenbeck' n s (F (t - s)) x
  have h0 : h 0 = F t x := by
    have := ornsteinUhlenbeck'_at_zero (n := n) (f := F t) (x := x) hFt_int'
    simpa [h]
  have ht' : h t = ornsteinUhlenbeck' n t (F 0) x := by
    simp [h]
  have hMono : MonotoneOn h (Set.Icc (0 : ℝ) t) := by
    have h_diff : DifferentiableOn ℝ h (Set.Ioo (0 : ℝ) t) := by
      intro r hr
      exact (h_deriv r hr).differentiableAt.differentiableWithinAt
    have h_deriv_nonneg : ∀ r ∈ Set.Ioo (0 : ℝ) t, 0 ≤ deriv h r := by
      intro r hr
      have hderiv := h_deriv r hr
      have hderiv_eq : deriv h r =
          ornsteinUhlenbeck' n r (fun y => ouGenerator (F (t - r)) y - dF (t - r) y) x := by
        simpa [h] using hderiv.deriv
      have htr : t - r ∈ Set.Ioo (0 : ℝ) t := Ioo_sub_mem_Ioo hr
      rw [hderiv_eq]
      unfold ornsteinUhlenbeck' gaussianNoiseOp
      refine MeasureTheory.integral_nonneg ?_
      intro z
      set y : Fin n → ℝ :=
        fun i => Real.exp (-r) * x i + Real.sqrt (1 - Real.exp (-r) ^ 2) * z i
      have hineq : dF (t - r) y ≤ ouGenerator (F (t - r)) y :=
        h_subsol (t - r) htr y
      have : 0 ≤ ouGenerator (F (t - r)) y - dF (t - r) y := by linarith
      simpa [y, sub_eq_add_neg, add_comm, add_left_comm, add_assoc, mul_assoc] using this
    have hD : Convex ℝ (Set.Icc (0 : ℝ) t) := convex_Icc _ _
    have hInt : interior (Set.Icc (0 : ℝ) t) = Set.Ioo (0 : ℝ) t := by
      simp
    refine monotoneOn_of_deriv_nonneg (D := Set.Icc (0 : ℝ) t) hD ?_ ?_ ?_
    · simpa [h, hInt] using h_cont
    · simpa [hInt] using h_diff
    · intro r hr
      have : r ∈ Set.Ioo (0 : ℝ) t := by simpa [hInt] using hr
      exact h_deriv_nonneg r this
  have : h 0 ≤ h t := by
    have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) t := ⟨le_rfl, le_of_lt ht⟩
    have htmem : t ∈ Set.Icc (0 : ℝ) t := ⟨le_of_lt ht, le_rfl⟩
    exact hMono h0mem htmem (le_of_lt ht)
  simpa [h0, ht'] using this

end Derivative

section Comparison

variable {n : ℕ}

/-!
## Continuity of `s ↦ P_s(F(t - s))(x)`
-/

/-- Dominated continuity for `h(s) = ornsteinUhlenbeck' n s (F (t - s)) x`: if each `F u`,
`u ∈ [0,t]`, is continuous with the uniform bound `‖F u y‖ ≤ C * (1 + ‖y‖ ^ m)`, and for each `z`
the map `s ↦ F (t - s) (ouPath s x z)` is continuous on `[0,t]`, then `h` is continuous on
`[0,t]`. This gives the hypothesis `h_cont` of
`ornsteinUhlenbeck'_comparison_subsolution_of_hasDerivAt`. -/

lemma continuousOn_ornsteinUhlenbeck'_comp_of_dominated
    (t : ℝ) (x : Fin n → ℝ)
    (F : ℝ → (Fin n → ℝ) → ℝ)
    (hF_cont : ∀ u ∈ Set.Icc (0 : ℝ) t, Continuous (F u))
    {C m : ℝ} (hC : 0 < C) (hm : 0 ≤ m)
    (hF_bound : ∀ u ∈ Set.Icc (0 : ℝ) t, ∀ y, ‖F u y‖ ≤ C * (1 + ‖y‖ ^ m))
    (hcont : ∀ z : Fin n → ℝ,
      ContinuousOn (fun s : ℝ => F (t - s) (ouPath (n := n) s x z)) (Set.Icc (0 : ℝ) t)) :
    ContinuousOn (fun s : ℝ => ornsteinUhlenbeck' n s (F (t - s)) x) (Set.Icc (0 : ℝ) t) := by
  classical
  let γn : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have hrewrite :
      (fun s : ℝ => ornsteinUhlenbeck' n s (F (t - s)) x) =
        fun s : ℝ => ∫ z : Fin n → ℝ, F (t - s) (ouPath (n := n) s x z) ∂γn := by
    funext s
    simpa [γn] using (ornsteinUhlenbeck'_eq_integral_ouPath (n := n) (t := s) (f := F (t - s)) (x := x))
  -- Use the same `z`-polynomial domination as in `integrable_comp_ouPath_of_polynomial_growth`.
  set K : ℝ := 1 + (2 : ℝ) ^ m * ‖x‖ ^ m + (2 : ℝ) ^ m
  set bound : (Fin n → ℝ) → ℝ := fun z => (C * K) * (1 + ‖z‖ ^ m)
  have hbound_int : Integrable bound γn := by
    simpa [γn, bound, mul_assoc] using (polynomial_times_gaussian_integrable (n := n) (C * K) m hm)
  -- domination uniform in `s ∈ [0,t]`
  have hbound :
      ∀ s ∈ Set.Icc (0 : ℝ) t, ∀ᵐ z ∂γn, ‖F (t - s) (ouPath (n := n) s x z)‖ ≤ bound z := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    have hts : t - s ∈ Set.Icc (0 : ℝ) t := Icc_sub_mem_Icc hs
    refine ae_of_all _ ?_
    intro z
    have hpoly : 1 + ‖ouPath (n := n) s x z‖ ^ m ≤ K * (1 + ‖z‖ ^ m) := by
      simpa [K] using ouPath_one_add_rpow_bound s hs0 x z m hm
    calc
      ‖F (t - s) (ouPath (n := n) s x z)‖
          ≤ C * (1 + ‖ouPath (n := n) s x z‖ ^ m) := hF_bound (t - s) hts _
      _ ≤ C * (K * (1 + ‖z‖ ^ m)) := by gcongr
      _ = bound z := by simp [bound, mul_assoc, mul_left_comm, mul_comm, mul_add]
  -- Measurability in the `z`-variable for each `s`.
  have hmeas :
      ∀ s ∈ Set.Icc (0 : ℝ) t, AEStronglyMeasurable (fun z : Fin n → ℝ =>
          F (t - s) (ouPath (n := n) s x z)) γn := by
    intro s hs
    have hts : t - s ∈ Set.Icc (0 : ℝ) t := Icc_sub_mem_Icc hs
    exact ((hF_cont (t - s) hts).comp (continuous_ouPath_z (n := n) s x)).aestronglyMeasurable
  rw [hrewrite]
  refine MeasureTheory.continuousOn_of_dominated (μ := γn)
    (F := fun s z => F (t - s) (ouPath (n := n) s x z)) (bound := bound) (s := Set.Icc (0 : ℝ) t)
    hmeas hbound hbound_int ?_
  refine ae_of_all _ ?_
  intro z
  exact hcont z

end Comparison

end Gaussian
