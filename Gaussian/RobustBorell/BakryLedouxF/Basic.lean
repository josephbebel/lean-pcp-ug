import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Order.Star.Real
import Gaussian.CDF.Quantile
import Gaussian.Calculus.Gradient.Basic
import Gaussian.OU.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
open Finset

namespace Gaussian.RobustBorell

open BigOperators Real _root_.MeasureTheory

open Classical

/-!
# Bakry–Ledoux quantity for the sharp `‖∇v_t‖` bound

This file defines the parabolic comparison quantity `F(t,x)` used by Mossel–Neeman to prove the
sharp gradient/Lipschitz bound for

`v_t(x) = Φ⁻¹(P_t f(x))`,

and proves its basic sign properties.
-/

section Definitions

variable {n : ℕ} (f : (Fin n → ℝ) → ℝ)

/-- `u_t = P_t f`, the Ornstein–Uhlenbeck semigroup at time `t` applied to `f`. -/
noncomputable abbrev u (t : ℝ) (x : Fin n → ℝ) : ℝ :=
  ornsteinUhlenbeck' n t f x

/-- `v_t = Φ⁻¹(P_t f)`, the Gaussian quantile of the smoothed function. -/
noncomputable abbrev v (t : ℝ) (x : Fin n → ℝ) : ℝ :=
  stdNormalQuantile (u (n := n) f t x)

/-- The standard normal density `φ(x) = exp(-x²/2) / sqrt(2π)`. -/
noncomputable abbrev stdNormalPdf (x : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal 0 (1 : NNReal) x

/-- `I(t,x) = φ(Φ⁻¹(u_t(x)))`, the Gaussian isoperimetric profile evaluated at `P_t f(x)`. -/
noncomputable abbrev I (t : ℝ) (x : Fin n → ℝ) : ℝ :=
  stdNormalPdf (v (n := n) f t x)

/-- The carré du champ `Γ(u_t)(x) = ∑ᵢ (∂ᵢ u_t(x))² = ‖∇ P_t f(x)‖²`. -/
noncomputable abbrev Γu (t : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (gradient' (u (n := n) f t) x i) ^ 2

/-- The Bakry–Ledoux comparison quantity:

`F(t,x) = (exp(2t) - 1) * Γ(u_t)(x) - I(u_t(x))^2`

where `u_t = P_t f` and `I = φ ∘ Φ⁻¹`.
-/
noncomputable def bakryLedouxF (t : ℝ) (x : Fin n → ℝ) : ℝ :=
  (Real.exp (2 * t) - 1) * Γu (n := n) f t x - (I (n := n) f t x) ^ 2

end Definitions

section BasicLemmas

variable {n : ℕ} (f : (Fin n → ℝ) → ℝ)

lemma bakryLedouxF_zero_nonpos (x : Fin n → ℝ) :
    bakryLedouxF (n := n) f 0 x ≤ 0 := by
  -- At `t = 0`, the prefactor `exp(0) - 1` vanishes, so `F(0,x) = -I(0,x)^2`.
  have : 0 ≤ (I (n := n) f 0 x) ^ 2 := sq_nonneg _
  -- `F(0,x) = 0 - I(0,x)^2`.
  simpa [bakryLedouxF, I] using (neg_nonpos.2 this)

lemma ornsteinUhlenbeck'_nonpos {t : ℝ} {g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hg : ∀ y, g y ≤ 0) : ornsteinUhlenbeck' n t g x ≤ 0 := by
  -- `P_t g` is an integral of `g` against a probability measure, hence preserves `≤ 0`.
  unfold ornsteinUhlenbeck' gaussianNoiseOp
  refine MeasureTheory.integral_nonpos ?_
  intro z
  exact hg _

/-- `P_t F(0, ·) ≤ 0`: the semigroup applied to the initial value of the Bakry–Ledoux quantity is
nonpositive. -/
lemma ornsteinUhlenbeck'_bakryLedouxF0_nonpos (t : ℝ) (x : Fin n → ℝ) :
    ornsteinUhlenbeck' n t (bakryLedouxF (n := n) f 0) x ≤ 0 := by
  refine ornsteinUhlenbeck'_nonpos (n := n) (t := t) (x := x) ?_
  intro y
  exact bakryLedouxF_zero_nonpos (n := n) f y

end BasicLemmas

end Gaussian.RobustBorell
