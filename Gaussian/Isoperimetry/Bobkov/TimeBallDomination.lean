import Gaussian.Isoperimetry.Bobkov.Weights
import Gaussian.Isoperimetry.Bobkov.TimeBallPolyBound
import Gaussian.Isoperimetry.Bobkov.Domination
import Gaussian.BakryLedoux.Growth.Lift
import Gaussian.Isoperimetry.PolynomialNorms
import Gaussian.Isoperimetry.Bobkov.Hypotheses
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory Asymptotics
open BobkovHelpers

variable {n : ℕ}

set_option maxHeartbeats 600000

/-!
# Time-uniform polynomial bounds for the weighted Bobkov velocity

Fix `t > 0`. Under the hypotheses `BobkovTimeBallGrowthData f` (`f` is `C⁴`, its first three
derivatives have polynomial growth, and `ε ≤ f ≤ 1 - ε`), this file bounds the weighted Bobkov
velocity `bobkovVelocityWeightEuc f s x` by `C * (1 + ‖x.ofLp‖ ^ m')` uniformly for `s` in
`Metric.ball t (t/2)` (`bobkovVelocityWeight_polyBound_on_ball_of_iteratedFDeriv`), and deduces an
integrable dominating function for it on that time ball
(`bobkovVelocityWeight_hbound_on_ball_of_iteratedFDeriv`).

The main input is `iteratedFDeriv_ornsteinUhlenbeckEuc_norm_bound_on_ball`, which bounds
`‖iteratedFDeriv ℝ k (ornsteinUhlenbeckEuc n s f) x‖` uniformly on the time ball. Two auxiliary
lemmas bound the Ornstein–Uhlenbeck (OU) generator `ouGeneratorEuc u` and its derivative in terms
of polynomial bounds on the derivatives of `u`.
-/

private lemma timeBall_pos {t s : ℝ} (ht : 0 < t) (hs : s ∈ Metric.ball t (t / 2)) : 0 < s := by
  have hs' : |s - t| < t / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hs
  have : t - t / 2 < s := by linarith [abs_lt.mp hs' |>.1]
  have : 0 < t / 2 := by linarith
  linarith

private lemma timeBall_nonneg {t s : ℝ} (ht : 0 < t) (hs : s ∈ Metric.ball t (t / 2)) : 0 ≤ s :=
  le_of_lt (timeBall_pos (t := t) ht hs)

private lemma norm_fderiv_fderiv_eq_norm_iteratedFDeriv_two {n : ℕ}
    (g : GaussianSpaceEuc n → ℝ) (x : GaussianSpaceEuc n) :
    ‖fderiv ℝ (fderiv ℝ g) x‖ = ‖iteratedFDeriv ℝ 2 g x‖ := by
  -- `‖D²g‖ = ‖D(Dg)‖` via `norm_iteratedFDeriv_fderiv` and `norm_iteratedFDeriv_one`.
  have h :=
    (norm_iteratedFDeriv_fderiv (f := g) (x := x) (n := 1) : ‖iteratedFDeriv ℝ 1 (fderiv ℝ g) x‖ =
      ‖iteratedFDeriv ℝ (1 + 1) g x‖)
  simpa [norm_iteratedFDeriv_one, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h

lemma ornsteinUhlenbeckEuc_contDiff_three_of_timeBall
    {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hball : BobkovTimeBallGrowthData f)
    (t s : ℝ) (ht : 0 < t) (hs : s ∈ Metric.ball t (t / 2)) :
    ContDiff ℝ 3 (ornsteinUhlenbeckEuc n s f) := by
  classical
  let C₁ := hball.iteratedGrowth.C₁
  let C₂ := hball.iteratedGrowth.C₂
  let C₃ := hball.iteratedGrowth.C₃
  let m := hball.iteratedGrowth.m
  have hC₁ : 0 < C₁ := hball.iteratedGrowth.C₁_pos
  have hC₂ : 0 < C₂ := hball.iteratedGrowth.C₂_pos
  have hC₃ : 0 < C₃ := hball.iteratedGrowth.C₃_pos
  have hm : 0 ≤ m := hball.iteratedGrowth.m_nonneg
  have hf1 : ∀ x, ‖iteratedFDeriv ℝ 1 f x‖ ≤ C₁ * (1 + ‖x‖ ^ m) :=
    hball.iteratedGrowth.bound1
  have hf2 : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C₂ * (1 + ‖x‖ ^ m) :=
    hball.iteratedGrowth.bound2
  have hf3 : ∀ x, ‖iteratedFDeriv ℝ 3 f x‖ ≤ C₃ * (1 + ‖x‖ ^ m) :=
    hball.iteratedGrowth.bound3
  have hf_smooth : ContDiff ℝ 4 f := hball.smooth4
  obtain ⟨ε, hε_pos, hε_half, hε⟩ := hball.uniformInterior.exists_uniform
  have hf_meas : Measurable f := hf_smooth.continuous.measurable
  have hf_c2 : ContDiff ℝ 2 f := hf_smooth.of_le (by norm_num)
  have hf_c3 : ContDiff ℝ 3 f := hf_smooth.of_le (by norm_num)
  have hf_c4 : ContDiff ℝ 4 f := hf_smooth
  obtain ⟨Cu1, hCu1_pos, hu1⟩ :=
    iteratedFDeriv_ornsteinUhlenbeckEuc_norm_bound_on_ball (n := n) 1 (by norm_num) f hf_c2 t ht
      C₁ m hC₁ hm hf1
  obtain ⟨Cu2, hCu2_pos, hu2⟩ :=
    iteratedFDeriv_ornsteinUhlenbeckEuc_norm_bound_on_ball (n := n) 2 (by norm_num) f hf_c3 t ht
      C₂ m hC₂ hm hf2
  obtain ⟨Cu3, hCu3_pos, hu3⟩ :=
    iteratedFDeriv_ornsteinUhlenbeckEuc_norm_bound_on_ball (n := n) 3 (by norm_num) f hf_c4 t ht
      C₃ m hC₃ hm hf3
  have hu_contDiff : ContDiff ℝ 3 (ornsteinUhlenbeckEuc n s f) := by
    let g : (Fin n → ℝ) → ℝ := fun y => f (WithLp.toLp 2 y)
    have hg_smooth : ContDiff ℝ 4 g := hf_smooth.comp PiLp.contDiff_toLp
    have hg0 : ∀ y, ‖g y‖ ≤ 2 := by
      intro y
      have hf_le_one : f (WithLp.toLp 2 y) ≤ 1 := by
        have := (hε (WithLp.toLp 2 y)).2
        linarith
      have hf_ge_zero : 0 ≤ f (WithLp.toLp 2 y) := by
        have := (hε (WithLp.toLp 2 y)).1
        linarith [hε_pos]
      have : ‖g y‖ ≤ 1 := by
        simpa [g, Real.norm_eq_abs, abs_of_nonneg hf_ge_zero] using hf_le_one
      linarith
    have hg_growth : ∀ j ≤ 3, ∃ C mj : ℝ, 0 < C ∧ 0 ≤ mj ∧
        ∀ y, ‖iteratedFDeriv ℝ j g y‖ ≤ C * (1 + ‖y‖ ^ mj) := by
      intro j hj
      cases j with
      | zero =>
        refine ⟨2, 0, by norm_num, by norm_num, fun y => ?_⟩
        have hy : ‖iteratedFDeriv ℝ 0 g y‖ ≤ 2 := by
          simpa [norm_iteratedFDeriv_zero] using hg0 y
        simpa [Real.rpow_zero] using (le_trans hy (by nlinarith))
      | succ j =>
        have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        rcases hj' with rfl | hj'
        · have h1 :=
            growth_L2_to_sup_norm (n := n) (k := 1) (by norm_num) (f := f)
              (C := C₁) (m := m) hC₁ hm
              (hf := (hf_smooth.of_le (by norm_num) : ContDiff ℝ 1 f)) (hf_growth := hf1)
          refine ⟨Real.sqrt n ^ (1 : ℕ) * Real.sqrt n ^ m * C₁ + 1, m, by positivity, hm, fun y => ?_⟩
          have h1y : ‖iteratedFDeriv ℝ 1 g y‖ ≤
              Real.sqrt n ^ (1 : ℕ) * Real.sqrt n ^ m * C₁ * (1 + ‖y‖ ^ m) := by
            simpa [g] using h1 y
          have hpos : 0 ≤ 1 + ‖y‖ ^ m := by positivity
          exact h1y.trans (mul_le_add_one_mul _ _ hpos)
        rcases hj' with rfl | rfl
        · have h2 :=
            growth_L2_to_sup_norm (n := n) (k := 2) (by norm_num) (f := f)
              (C := C₂) (m := m) hC₂ hm
              (hf := (hf_smooth.of_le (by norm_num) : ContDiff ℝ 2 f)) (hf_growth := hf2)
          refine ⟨Real.sqrt n ^ (2 : ℕ) * Real.sqrt n ^ m * C₂ + 1, m, by positivity, hm, fun y => ?_⟩
          have h2y : ‖iteratedFDeriv ℝ 2 g y‖ ≤
              Real.sqrt n ^ (2 : ℕ) * Real.sqrt n ^ m * C₂ * (1 + ‖y‖ ^ m) := by
            simpa [g] using h2 y
          have hpos : 0 ≤ 1 + ‖y‖ ^ m := by positivity
          exact h2y.trans (mul_le_add_one_mul _ _ hpos)
        · have h3 :=
            growth_L2_to_sup_norm (n := n) (k := 3) (by norm_num) (f := f)
              (C := C₃) (m := m) hC₃ hm
              (hf := (hf_smooth.of_le (by norm_num) : ContDiff ℝ 3 f)) (hf_growth := hf3)
          refine ⟨Real.sqrt n ^ (3 : ℕ) * Real.sqrt n ^ m * C₃ + 1, m, by positivity, hm, fun y => ?_⟩
          have h3y : ‖iteratedFDeriv ℝ 3 g y‖ ≤
              Real.sqrt n ^ (3 : ℕ) * Real.sqrt n ^ m * C₃ * (1 + ‖y‖ ^ m) := by
            simpa [g] using h3 y
          have hpos : 0 ≤ 1 + ‖y‖ ^ m := by positivity
          exact h3y.trans (mul_le_add_one_mul _ _ hpos)
    have hPt : ContDiff ℝ 3 (ornsteinUhlenbeck' n s g) :=
      ornsteinUhlenbeck'_contDiff_of_contDiff_succ (n := n) (k := 3) g s
        (timeBall_pos (t := t) ht hs) hg_smooth hg_growth
    change ContDiff ℝ 3
      ((ornsteinUhlenbeck' n s fun y => f (WithLp.toLp 2 y)) ∘ WithLp.ofLp)
    simpa [ornsteinUhlenbeckEuc, g, Function.comp_def] using hPt.comp PiLp.contDiff_ofLp
  exact hu_contDiff

lemma ouGeneratorEuc_polyBound_of_fderivBounds
    {n : ℕ} (u : GaussianSpaceEuc n → ℝ) (m Cu1 Cu2 : ℝ)
    (hm : 0 ≤ m) (hCu1_pos : 0 < Cu1) (hCu2_pos : 0 < Cu2)
    (hu_diffAt : ∀ x, DifferentiableAt ℝ u x)
    (hDu : ∀ x, ‖fderiv ℝ u x‖ ≤ Cu1 * (1 + ‖x‖ ^ m))
    (hD2u : ∀ x, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ Cu2 * (1 + ‖x‖ ^ m)) :
    ∀ x, |ouGeneratorEuc u x| ≤
      ((n : ℝ) * (2 * Cu2 + 4 * Cu1) + 1) * (1 + ‖x‖ ^ (m + 1)) := by
  intro x
  have hΓ : DifferentiableAt ℝ u x := hu_diffAt x
  have hLu0 := ouGeneratorEuc_norm_le (n := n) u x hΓ
  have hx_nn : 0 ≤ ‖x‖ := norm_nonneg x
  have hpoly1 : 1 + ‖x‖ ^ m ≤ 2 * (1 + ‖x‖ ^ (m + 1)) :=
    poly_lift_one_plus_rpow hx_nn hm
  have hpolyx : ‖x‖ * (1 + ‖x‖ ^ m) ≤ 4 * (1 + ‖x‖ ^ (m + 1)) :=
    mul_one_plus_rpow_le_four hx_nn hm
  have hLu_abs :
      |ouGeneratorEuc u x| ≤
        (n : ℝ) * (Cu2 * (1 + ‖x‖ ^ m)) +
          (n : ℝ) * ‖x‖ * (Cu1 * (1 + ‖x‖ ^ m)) := by
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have h1 :
        (n : ℝ) * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤
          (n : ℝ) * (Cu2 * (1 + ‖x‖ ^ m)) :=
      mul_le_mul_of_nonneg_left (hD2u x) hn_nn
    have h2 :
        (n : ℝ) * ‖x‖ * ‖fderiv ℝ u x‖ ≤
          (n : ℝ) * ‖x‖ * (Cu1 * (1 + ‖x‖ ^ m)) := by
      have := mul_le_mul_of_nonneg_left (hDu x) (mul_nonneg hn_nn hx_nn)
      simpa [mul_assoc] using this
    have hLu0' :
        |ouGeneratorEuc u x| ≤
          (n : ℝ) * ‖fderiv ℝ (fderiv ℝ u) x‖ +
            (n : ℝ) * ‖x‖ * ‖fderiv ℝ u x‖ := by
      simpa [Real.norm_eq_abs, abs_mul, mul_assoc, mul_left_comm, mul_comm] using hLu0
    exact hLu0'.trans (add_le_add h1 h2)
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hCu1_nn : (0 : ℝ) ≤ Cu1 := le_of_lt hCu1_pos
  have hCu2_nn : (0 : ℝ) ≤ Cu2 := le_of_lt hCu2_pos
  have hA : 0 ≤ (1 + ‖x‖ ^ (m + 1)) := by positivity
  have hterm1 :
      (n : ℝ) * (Cu2 * (1 + ‖x‖ ^ m)) ≤
        (n : ℝ) * (Cu2 * (2 * (1 + ‖x‖ ^ (m + 1)))) := by
    have h := mul_le_mul_of_nonneg_left hpoly1 hCu2_nn
    exact mul_le_mul_of_nonneg_left h hn_nn
  have hterm2 :
      (n : ℝ) * ‖x‖ * (Cu1 * (1 + ‖x‖ ^ m)) ≤
        (n : ℝ) * (Cu1 * (4 * (1 + ‖x‖ ^ (m + 1)))) := by
    have h := mul_le_mul_of_nonneg_left hpolyx hCu1_nn
    have h := mul_le_mul_of_nonneg_left h hn_nn
    simpa [mul_assoc, mul_left_comm, mul_comm] using h
  calc
    |ouGeneratorEuc u x| ≤
        (n : ℝ) * (Cu2 * (2 * (1 + ‖x‖ ^ (m + 1)))) +
          (n : ℝ) * (Cu1 * (4 * (1 + ‖x‖ ^ (m + 1)))) :=
      hLu_abs.trans (add_le_add hterm1 hterm2)
    _ = ((n : ℝ) * (2 * Cu2 + 4 * Cu1)) * (1 + ‖x‖ ^ (m + 1)) := by ring
    _ ≤ ((n : ℝ) * (2 * Cu2 + 4 * Cu1) + 1) * (1 + ‖x‖ ^ (m + 1)) := by
      have ha :
          (n : ℝ) * (2 * Cu2 + 4 * Cu1) ≤
            (n : ℝ) * (2 * Cu2 + 4 * Cu1) + 1 :=
        le_add_of_nonneg_right (by positivity)
      exact mul_le_mul_of_nonneg_right ha hA

lemma fderiv_ouGeneratorEuc_polyBound_of_iteratedFDerivBounds
    {n : ℕ} (u : GaussianSpaceEuc n → ℝ) (m Cu1 Cu2 Cu3 : ℝ)
    (hm : 0 ≤ m) (hCu1_pos : 0 < Cu1) (hCu2_pos : 0 < Cu2) (hCu3_pos : 0 < Cu3)
    (hu_contDiff : ContDiff ℝ 3 u)
    (hDu : ∀ x, ‖fderiv ℝ u x‖ ≤ Cu1 * (1 + ‖x‖ ^ m))
    (hD2u : ∀ x, ‖iteratedFDeriv ℝ 2 u x‖ ≤ Cu2 * (1 + ‖x‖ ^ m))
    (hD3u : ∀ x, ‖iteratedFDeriv ℝ 3 u x‖ ≤ Cu3 * (1 + ‖x‖ ^ m)) :
    ∀ x, ‖fderiv ℝ (ouGeneratorEuc u) x‖ ≤
      ((n : ℝ) ^ 2 * (2 * Cu3 + 4 * Cu2) + (n : ℝ) * (2 * Cu1) + 1) *
        (1 + ‖x‖ ^ (m + 1)) := by
  intro x
  have h_fderivLu := fderiv_ouGeneratorEuc_bound (n := n) u hu_contDiff x
  have hx_nn : 0 ≤ ‖x‖ := norm_nonneg x
  have hpoly1 : 1 + ‖x‖ ^ m ≤ 2 * (1 + ‖x‖ ^ (m + 1)) :=
    poly_lift_one_plus_rpow hx_nn hm
  have hpolyx : ‖x‖ * (1 + ‖x‖ ^ m) ≤ 4 * (1 + ‖x‖ ^ (m + 1)) :=
    mul_one_plus_rpow_le_four hx_nn hm
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn2_nn : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
  have hCu1_nn : (0 : ℝ) ≤ Cu1 := le_of_lt hCu1_pos
  have hCu2_nn : (0 : ℝ) ≤ Cu2 := le_of_lt hCu2_pos
  have hCu3_nn : (0 : ℝ) ≤ Cu3 := le_of_lt hCu3_pos
  have hA : 0 ≤ (1 + ‖x‖ ^ (m + 1)) := by positivity
  calc
    ‖fderiv ℝ (ouGeneratorEuc u) x‖ ≤
        n ^ 2 * ‖iteratedFDeriv ℝ 3 u x‖ + n * ‖fderiv ℝ u x‖ +
          n ^ 2 * ‖x‖ * ‖iteratedFDeriv ℝ 2 u x‖ := h_fderivLu
    _ ≤ (n : ℝ) ^ 2 * (Cu3 * (2 * (1 + ‖x‖ ^ (m + 1)))) +
          (n : ℝ) * (Cu1 * (2 * (1 + ‖x‖ ^ (m + 1)))) +
          (n : ℝ) ^ 2 * (Cu2 * (4 * (1 + ‖x‖ ^ (m + 1)))) := by
      have h3 :
          (n : ℝ) ^ 2 * ‖iteratedFDeriv ℝ 3 u x‖ ≤
            (n : ℝ) ^ 2 * (Cu3 * (2 * (1 + ‖x‖ ^ (m + 1)))) := by
        have h : ‖iteratedFDeriv ℝ 3 u x‖ ≤ Cu3 * (2 * (1 + ‖x‖ ^ (m + 1))) := by
          have h' := mul_le_mul_of_nonneg_left hpoly1 hCu3_nn
          exact (hD3u x).trans h'
        exact mul_le_mul_of_nonneg_left h hn2_nn
      have h1 :
          (n : ℝ) * ‖fderiv ℝ u x‖ ≤
            (n : ℝ) * (Cu1 * (2 * (1 + ‖x‖ ^ (m + 1)))) := by
        have h : ‖fderiv ℝ u x‖ ≤ Cu1 * (2 * (1 + ‖x‖ ^ (m + 1))) := by
          have h' := mul_le_mul_of_nonneg_left hpoly1 hCu1_nn
          exact (hDu x).trans h'
        exact mul_le_mul_of_nonneg_left h hn_nn
      have h2 :
          (n : ℝ) ^ 2 * ‖x‖ * ‖iteratedFDeriv ℝ 2 u x‖ ≤
            (n : ℝ) ^ 2 * (Cu2 * (4 * (1 + ‖x‖ ^ (m + 1)))) := by
        have h : ‖x‖ * ‖iteratedFDeriv ℝ 2 u x‖ ≤
            Cu2 * (4 * (1 + ‖x‖ ^ (m + 1))) := by
          have hbase := mul_le_mul_of_nonneg_left (hD2u x) (norm_nonneg x)
          have h' := mul_le_mul_of_nonneg_left hpolyx hCu2_nn
          have hmid : ‖x‖ * (Cu2 * (1 + ‖x‖ ^ m)) ≤
              Cu2 * (4 * (1 + ‖x‖ ^ (m + 1))) := by
            simpa [mul_assoc, mul_left_comm, mul_comm] using h'
          exact hbase.trans hmid
        have h' := mul_le_mul_of_nonneg_left h hn2_nn
        simpa [mul_assoc] using h'
      have h := add_le_add (add_le_add h3 h1) h2
      simpa [mul_assoc, add_assoc] using h
    _ = ((n : ℝ) ^ 2 * (2 * Cu3 + 4 * Cu2) + (n : ℝ) * (2 * Cu1)) *
          (1 + ‖x‖ ^ (m + 1)) := by ring
    _ ≤ ((n : ℝ) ^ 2 * (2 * Cu3 + 4 * Cu2) + (n : ℝ) * (2 * Cu1) + 1) *
          (1 + ‖x‖ ^ (m + 1)) := by
      have ha :
          (n : ℝ) ^ 2 * (2 * Cu3 + 4 * Cu2) + (n : ℝ) * (2 * Cu1) ≤
            (n : ℝ) ^ 2 * (2 * Cu3 + 4 * Cu2) + (n : ℝ) * (2 * Cu1) + 1 :=
        le_add_of_nonneg_right (by positivity)
      exact mul_le_mul_of_nonneg_right ha hA

/-- For `t > 0`, the weighted Bobkov velocity is bounded by `C * (1 + ‖x.ofLp‖ ^ m')` for some
`C > 0`, `m' ≥ 0`, uniformly in `x` and in `s ∈ Metric.ball t (t/2)`, assuming
`BobkovTimeBallGrowthData f` (polynomial bounds on the first three iterated derivatives of `f`,
`C⁴` smoothness and uniform interior bounds). -/
lemma bobkovVelocityWeight_polyBound_on_ball_of_iteratedFDeriv
    {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hball : BobkovTimeBallGrowthData f)
    (t : ℝ) (ht : 0 < t) :
    ∃ C m' : ℝ, 0 < C ∧ 0 ≤ m' ∧
      ∀ x : GaussianSpaceEuc n, ∀ s ∈ Metric.ball t (t / 2),
        ‖bobkovVelocityWeightEuc f s x‖ ≤ C * (1 + ‖x.ofLp‖ ^ m') := by
  classical
  let C₁ := hball.iteratedGrowth.C₁
  let C₂ := hball.iteratedGrowth.C₂
  let C₃ := hball.iteratedGrowth.C₃
  let m := hball.iteratedGrowth.m
  have hC₁ : 0 < C₁ := hball.iteratedGrowth.C₁_pos
  have hC₂ : 0 < C₂ := hball.iteratedGrowth.C₂_pos
  have hC₃ : 0 < C₃ := hball.iteratedGrowth.C₃_pos
  have hm : 0 ≤ m := hball.iteratedGrowth.m_nonneg
  have hf1 : ∀ x, ‖iteratedFDeriv ℝ 1 f x‖ ≤ C₁ * (1 + ‖x‖ ^ m) :=
    hball.iteratedGrowth.bound1
  have hf2 : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C₂ * (1 + ‖x‖ ^ m) :=
    hball.iteratedGrowth.bound2
  have hf3 : ∀ x, ‖iteratedFDeriv ℝ 3 f x‖ ≤ C₃ * (1 + ‖x‖ ^ m) :=
    hball.iteratedGrowth.bound3
  have hf_smooth : ContDiff ℝ 4 f := hball.smooth4
  obtain ⟨ε, hε_pos, hε_half, hε⟩ := hball.uniformInterior.exists_uniform
  have hf_meas : Measurable f := hf_smooth.continuous.measurable

  -- Uniform bounds for first 3 derivatives of `u = P_s f` over the time ball.
  have hf_c2 : ContDiff ℝ 2 f := hf_smooth.of_le (by norm_num)
  have hf_c3 : ContDiff ℝ 3 f := hf_smooth.of_le (by norm_num)
  have hf_c4 : ContDiff ℝ 4 f := hf_smooth

  obtain ⟨Cu1, hCu1_pos, hu1⟩ :=
    iteratedFDeriv_ornsteinUhlenbeckEuc_norm_bound_on_ball (n := n) 1 (by norm_num) f hf_c2 t ht
      C₁ m hC₁ hm hf1
  obtain ⟨Cu2, hCu2_pos, hu2⟩ :=
    iteratedFDeriv_ornsteinUhlenbeckEuc_norm_bound_on_ball (n := n) 2 (by norm_num) f hf_c3 t ht
      C₂ m hC₂ hm hf2
  obtain ⟨Cu3, hCu3_pos, hu3⟩ :=
    iteratedFDeriv_ornsteinUhlenbeckEuc_norm_bound_on_ball (n := n) 3 (by norm_num) f hf_c4 t ht
      C₃ m hC₃ hm hf3

  -- Fix the final exponent `m' := 2m + 1` (absorbs products and drift factors).
  let m' : ℝ := 2 * m + 1
  have hm' : 0 ≤ m' := by linarith

  -- Weight is uniformly bounded on the time ball since `u` stays in `[ε, 1-ε]`.
  have h_weight_bound : ∃ B : ℝ, 0 < B ∧
      ∀ x s, s ∈ Metric.ball t (t / 2) →
        let u := ornsteinUhlenbeckEuc n s f
        let I := gaussianIsoProfile (u x)
        let gradNorm := eGradNorm u x
        let weight :=
          if I ^ 2 + gradNorm ^ 2 > 0 then 1 / Real.sqrt (I ^ 2 + gradNorm ^ 2) else 0
        |weight| ≤ B := by
    have hIε_pos : gaussianIsoProfile ε > 0 :=
      gaussianIsoProfile_pos ⟨hε_pos, by linarith⟩
    refine ⟨1 / gaussianIsoProfile ε, by positivity, ?_⟩
    intro x s hs
    have hu_mem : ornsteinUhlenbeckEuc n s f x ∈ Set.Icc ε (1 - ε) :=
      ornsteinUhlenbeckEuc_mem_Icc_one_sub_of_uniform_bounds f hf_meas hε_pos hε s x
    simpa [bobkovWeightEuc, bobkovRadicandEuc, one_div] using
      bobkovWeightEuc_abs_le_inv_iso_of_mem_Icc_one_sub
        (ornsteinUhlenbeckEuc n s f) ε hε_pos hε_half hu_mem

  obtain ⟨B, hB_pos, hB⟩ := h_weight_bound

  -- Quantile is uniformly bounded on `[ε, 1-ε]`.
  have h_quantile_bound : ∃ Bq : ℝ, 0 < Bq ∧
      ∀ x s, s ∈ Metric.ball t (t / 2) →
        let u := ornsteinUhlenbeckEuc n s f x
        |stdNormalQuantile u| ≤ Bq := by
    refine ⟨|stdNormalQuantile ε| + 1, by positivity, ?_⟩
    intro x s hs
    have hu_mem : ornsteinUhlenbeckEuc n s f x ∈ Set.Icc ε (1 - ε) :=
      ornsteinUhlenbeckEuc_mem_Icc_one_sub_of_uniform_bounds f hf_meas hε_pos hε s x
    exact
      (stdNormalQuantile_abs_le_abs_of_mem_Icc_one_sub hε_pos hε_half hu_mem).trans
        (by linarith)

  obtain ⟨Bq, hBq_pos, hBq⟩ := h_quantile_bound

  -- Fixed constants for generator bounds (depend only on `n`, `Cu*`).
  let CLu0 : ℝ := (n : ℝ) * (2 * Cu2 + 4 * Cu1) + 1
  let CLu1 : ℝ := (n : ℝ) ^ 2 * (2 * Cu3 + 4 * Cu2) + (n : ℝ) * (2 * Cu1) + 1
  have hCLu0_pos : 0 < CLu0 := by positivity
  have hCLu1_pos : 0 < CLu1 := by positivity

  -- Final constant and bound (after converting `‖x‖` to `‖x.ofLp‖`).
  let Cfinal : ℝ :=
    B * ((Bq + 1) * (2 * CLu0 + (n : ℝ) * Cu1 * CLu1 * 4)) * (1 + (Real.sqrt n) ^ m')
  have hCfinal_pos : 0 < Cfinal := by positivity
  refine ⟨Cfinal, m', hCfinal_pos, hm', ?_⟩
  intro x s hs
  have hs_pos : 0 < s := timeBall_pos (t := t) ht hs
  have hs_nonneg : 0 ≤ s := le_of_lt hs_pos

  let u : GaussianSpaceEuc n → ℝ := ornsteinUhlenbeckEuc n s f

  -- `u` is C³ in x (needed for generator bounds).
  have hu_contDiff : ContDiff ℝ 3 u :=
    ornsteinUhlenbeckEuc_contDiff_three_of_timeBall f hball t s ht hs

  have hu_diffAt : ∀ x, DifferentiableAt ℝ u x :=
    fun x => (hu_contDiff.differentiable (by decide)).differentiableAt

  -- Bound `|Lu|` and `‖fderiv Lu‖` uniformly on the time ball.
  have hDu : ∀ x, ‖fderiv ℝ u x‖ ≤ Cu1 * (1 + ‖x‖ ^ m) := by
    intro x
    have := hu1 s hs x
    simpa [u, norm_iteratedFDeriv_one] using this
  have hD2u : ∀ x, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ Cu2 * (1 + ‖x‖ ^ m) := by
    intro x
    have := hu2 s hs x
    simpa [u, norm_fderiv_fderiv_eq_norm_iteratedFDeriv_two] using this
  have hLu0 : ∀ x, |ouGeneratorEuc u x| ≤ CLu0 * (1 + ‖x‖ ^ (m + 1)) := by
    simpa [CLu0] using
      (ouGeneratorEuc_polyBound_of_fderivBounds (u := u) m Cu1 Cu2 hm hCu1_pos hCu2_pos
        hu_diffAt hDu hD2u)

  have hIterD2u : ∀ x, ‖iteratedFDeriv ℝ 2 u x‖ ≤ Cu2 * (1 + ‖x‖ ^ m) := by
    intro x
    exact hu2 s hs x
  have hIterD3u : ∀ x, ‖iteratedFDeriv ℝ 3 u x‖ ≤ Cu3 * (1 + ‖x‖ ^ m) := by
    intro x
    exact hu3 s hs x
  have hLu1 : ∀ x, ‖fderiv ℝ (ouGeneratorEuc u) x‖ ≤ CLu1 * (1 + ‖x‖ ^ (m + 1)) := by
    simpa [CLu1] using
      (fderiv_ouGeneratorEuc_polyBound_of_iteratedFDerivBounds (u := u) m Cu1 Cu2 Cu3 hm
        hCu1_pos hCu2_pos hCu3_pos hu_contDiff hDu hIterD2u hIterD3u)

  -- Bound the dot-product term in the velocity.
  have h_gradDot :
      ∀ x, |∑ i : Fin n, eGrad u x i * eGrad (ouGeneratorEuc u) x i|
        ≤ (n * Cu1 * CLu1 * 4) * (1 + ‖x‖ ^ m') := by
    intro x
    have hDu : ‖fderiv ℝ u x‖ ≤ Cu1 * (1 + ‖x‖ ^ m) := by
      have := hu1 s hs x
      simpa [u, norm_iteratedFDeriv_one] using this
    have hDLu : ‖fderiv ℝ (ouGeneratorEuc u) x‖ ≤ CLu1 * (1 + ‖x‖ ^ (m + 1)) := hLu1 x
    have hx_nn : 0 ≤ ‖x‖ := norm_nonneg x
    have hprod :
        (1 + ‖x‖ ^ m) * (1 + ‖x‖ ^ (m + 1)) ≤ 4 * (1 + ‖x‖ ^ (m + (m + 1))) := by
      simpa [add_assoc, add_comm, add_left_comm] using
        one_add_norm_rpow_mul_one_add_norm_rpow_le (x := ‖x‖) (m₁ := m) (m₂ := m + 1)
          hx_nn hm (by linarith)
    have h_m' : m + (m + 1) = m' := by simp [m', add_assoc, add_comm, two_mul]
    have h_sum :
        |∑ i : Fin n, eGrad u x i * eGrad (ouGeneratorEuc u) x i|
          ≤ ∑ i : Fin n, |eGrad u x i * eGrad (ouGeneratorEuc u) x i| :=
      Finset.abs_sum_le_sum_abs _ _
    have h_each : ∀ i : Fin n, |eGrad u x i * eGrad (ouGeneratorEuc u) x i|
        ≤ (Cu1 * (1 + ‖x‖ ^ m)) * (CLu1 * (1 + ‖x‖ ^ (m + 1))) := by
      intro i
      have hu_diffAt : DifferentiableAt ℝ u x := (hu_contDiff.differentiable (by decide)).differentiableAt
      have hLu_diffAt :
          DifferentiableAt ℝ (ouGeneratorEuc u) x := by
        have hLu_contDiff : ContDiff ℝ 1 (ouGeneratorEuc u) := by
          have hu_contDiff' : ContDiff ℝ (1 + 2) u := by
            change ContDiff ℝ 3 u
            exact hu_contDiff
          exact ouGeneratorEuc_contDiff (k := (1 : ℕ∞)) u hu_contDiff'
        exact (hLu_contDiff.differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0)).differentiableAt
      have h1 : |eGrad u x i| ≤ ‖fderiv ℝ u x‖ := eGrad_le_fderiv_norm u x i hu_diffAt
      have h2 : |eGrad (ouGeneratorEuc u) x i| ≤ ‖fderiv ℝ (ouGeneratorEuc u) x‖ :=
        eGrad_le_fderiv_norm (ouGeneratorEuc u) x i hLu_diffAt
      calc |eGrad u x i * eGrad (ouGeneratorEuc u) x i|
          = |eGrad u x i| * |eGrad (ouGeneratorEuc u) x i| := by simp [abs_mul]
        _ ≤ ‖fderiv ℝ u x‖ * ‖fderiv ℝ (ouGeneratorEuc u) x‖ := by gcongr
        _ ≤ (Cu1 * (1 + ‖x‖ ^ m)) * (CLu1 * (1 + ‖x‖ ^ (m + 1))) := by
            gcongr
    calc |∑ i : Fin n, eGrad u x i * eGrad (ouGeneratorEuc u) x i|
        ≤ ∑ i : Fin n, |eGrad u x i * eGrad (ouGeneratorEuc u) x i| := h_sum
      _ ≤ ∑ _i : Fin n, (Cu1 * (1 + ‖x‖ ^ m)) * (CLu1 * (1 + ‖x‖ ^ (m + 1))) := by
          exact Finset.sum_le_sum (fun i _ => h_each i)
      _ = n * ((Cu1 * (1 + ‖x‖ ^ m)) * (CLu1 * (1 + ‖x‖ ^ (m + 1)))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ n * (Cu1 * CLu1 * (4 * (1 + ‖x‖ ^ m'))) := by
          have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          have hCu1_nn : (0 : ℝ) ≤ Cu1 := le_of_lt hCu1_pos
          have hCLu1_nn : (0 : ℝ) ≤ CLu1 := le_of_lt hCLu1_pos
          have hpoly :
              (1 + ‖x‖ ^ m) * (1 + ‖x‖ ^ (m + 1)) ≤ 4 * (1 + ‖x‖ ^ m') := by
            simpa [h_m'] using hprod
          have hpoly' :
              (Cu1 * (1 + ‖x‖ ^ m)) * (CLu1 * (1 + ‖x‖ ^ (m + 1))) ≤
                (Cu1 * CLu1) * (4 * (1 + ‖x‖ ^ m')) := by
            have :
                (Cu1 * CLu1) * ((1 + ‖x‖ ^ m) * (1 + ‖x‖ ^ (m + 1))) ≤
                  (Cu1 * CLu1) * (4 * (1 + ‖x‖ ^ m')) :=
              mul_le_mul_of_nonneg_left hpoly (mul_nonneg hCu1_nn hCLu1_nn)
            simpa [mul_assoc, mul_left_comm, mul_comm] using this
          have := mul_le_mul_of_nonneg_left hpoly' hn_nn
          simpa [mul_assoc, mul_left_comm, mul_comm] using this
      _ = (n * Cu1 * CLu1 * 4) * (1 + ‖x‖ ^ m') := by ring

  -- Bound the generator term in the velocity.
  have h_vel :
      ∀ x, |bobkovVelocity f s x| ≤ (Bq + 1) * (2 * CLu0 + n * Cu1 * CLu1 * 4) * (1 + ‖x‖ ^ m') := by
    intro x
    -- First part: `I * I' * Lu`
    have hLu : |ouGeneratorEuc u x| ≤ CLu0 * (1 + ‖x‖ ^ (m + 1)) := hLu0 x
    have hLu_lift : |ouGeneratorEuc u x| ≤ (2 * CLu0) * (1 + ‖x‖ ^ m') := by
      have hx_nn : 0 ≤ ‖x‖ := norm_nonneg x
      have hpoly :
          1 + ‖x‖ ^ (m + 1) ≤ 2 * (1 + ‖x‖ ^ m') := by
        simpa [m'] using poly_lift_succ_to_two_mul_add_one (t := ‖x‖) (m := m) hx_nn hm
      have hCLu0_nn : (0 : ℝ) ≤ CLu0 := le_of_lt hCLu0_pos
      have :
          CLu0 * (1 + ‖x‖ ^ (m + 1)) ≤ CLu0 * (2 * (1 + ‖x‖ ^ m')) :=
        mul_le_mul_of_nonneg_left hpoly hCLu0_nn
      have hLu' : |ouGeneratorEuc u x| ≤ CLu0 * (2 * (1 + ‖x‖ ^ m')) := hLu.trans this
      calc |ouGeneratorEuc u x|
          ≤ CLu0 * (2 * (1 + ‖x‖ ^ m')) := hLu'
        _ = (2 * CLu0) * (1 + ‖x‖ ^ m') := by ring
    have hI_bound : |gaussianIsoProfile (u x)| ≤ 1 := gaussianIsoProfile_abs_le_one
    have hIq : |stdNormalQuantile (u x)| ≤ Bq := by simpa [u] using hBq x s hs
    have h_term1 :
        |gaussianIsoProfile (u x) * (-stdNormalQuantile (u x)) * ouGeneratorEuc u x|
          ≤ (Bq + 1) * (2 * CLu0) * (1 + ‖x‖ ^ m') := by
      have hq' : |(-stdNormalQuantile (u x))| ≤ Bq := by simpa [abs_neg] using hIq
      have hBq1 : 0 < Bq + 1 := by linarith [hBq_pos]
      have hIQ : |gaussianIsoProfile (u x)| * |(-stdNormalQuantile (u x))| ≤ Bq := by
        calc |gaussianIsoProfile (u x)| * |(-stdNormalQuantile (u x))|
            ≤ 1 * Bq := by gcongr
          _ = Bq := by ring
      have hIQ' : |gaussianIsoProfile (u x)| * |(-stdNormalQuantile (u x))| ≤ Bq + 1 :=
        le_trans hIQ (by linarith)
      calc |gaussianIsoProfile (u x) * (-stdNormalQuantile (u x)) * ouGeneratorEuc u x|
          = (|gaussianIsoProfile (u x)| * |(-stdNormalQuantile (u x))|) * |ouGeneratorEuc u x| := by
              simp [abs_mul, mul_comm]
        _ ≤ (Bq + 1) * |ouGeneratorEuc u x| := by
              exact mul_le_mul_of_nonneg_right hIQ' (abs_nonneg _)
        _ ≤ (Bq + 1) * ((2 * CLu0) * (1 + ‖x‖ ^ m')) := by
              exact mul_le_mul_of_nonneg_left hLu_lift (le_of_lt hBq1)
        _ = (Bq + 1) * (2 * CLu0) * (1 + ‖x‖ ^ m') := by ring
    -- Second part: dot product.
    have h_term2 :
        |∑ i : Fin n, eGrad u x i * eGrad (ouGeneratorEuc u) x i|
          ≤ (n * Cu1 * CLu1 * 4) * (1 + ‖x‖ ^ m') :=
      h_gradDot x
    -- Expand `bobkovVelocity`.
    have hbv :
        bobkovVelocity f s x =
          gaussianIsoProfile (u x) * (-stdNormalQuantile (u x)) * ouGeneratorEuc u x +
            (∑ i : Fin n, eGrad u x i * eGrad (ouGeneratorEuc u) x i) := by
      simp [bobkovVelocity, u, mul_comm]
    -- Triangle inequality.
    calc |bobkovVelocity f s x|
        = |gaussianIsoProfile (u x) * (-stdNormalQuantile (u x)) * ouGeneratorEuc u x +
              (∑ i : Fin n, eGrad u x i * eGrad (ouGeneratorEuc u) x i)| := by
              simp [hbv]
      _ ≤ |gaussianIsoProfile (u x) * (-stdNormalQuantile (u x)) * ouGeneratorEuc u x| +
            |∑ i : Fin n, eGrad u x i * eGrad (ouGeneratorEuc u) x i| := by
              simpa using
                (abs_add_le
                  (gaussianIsoProfile (u x) * (-stdNormalQuantile (u x)) * ouGeneratorEuc u x)
                  (∑ i : Fin n, eGrad u x i * eGrad (ouGeneratorEuc u) x i))
      _ ≤ (Bq + 1) * (2 * CLu0) * (1 + ‖x‖ ^ m') +
            (n * Cu1 * CLu1 * 4) * (1 + ‖x‖ ^ m') := by
            gcongr
      _ ≤ (Bq + 1) * (2 * CLu0 + n * Cu1 * CLu1 * 4) * (1 + ‖x‖ ^ m') := by
            have hBq1 : (1 : ℝ) ≤ Bq + 1 := by linarith [hBq_pos]
            have hnn : 0 ≤ (n * Cu1 * CLu1 * 4) * (1 + ‖x‖ ^ m') := by positivity
            have hterm2' :
                (n * Cu1 * CLu1 * 4) * (1 + ‖x‖ ^ m') ≤
                  (Bq + 1) * ((n * Cu1 * CLu1 * 4) * (1 + ‖x‖ ^ m')) := by
              simpa [one_mul] using (mul_le_mul_of_nonneg_right hBq1 hnn)
            calc
              (Bq + 1) * (2 * CLu0) * (1 + ‖x‖ ^ m') + (n * Cu1 * CLu1 * 4) * (1 + ‖x‖ ^ m')
                  ≤ (Bq + 1) * (2 * CLu0) * (1 + ‖x‖ ^ m') +
                      (Bq + 1) * ((n * Cu1 * CLu1 * 4) * (1 + ‖x‖ ^ m')) := by
                      have hadd :=
                        add_le_add_left hterm2' ((Bq + 1) * (2 * CLu0) * (1 + ‖x‖ ^ m'))
                      simpa [add_assoc, add_comm, add_left_comm] using hadd
              _ = (Bq + 1) * (2 * CLu0 + n * Cu1 * CLu1 * 4) * (1 + ‖x‖ ^ m') := by ring

  -- Combine velocity and weight, then convert `‖x‖` to `‖x.ofLp‖`.
  have hx_nn : 0 ≤ ‖x‖ := norm_nonneg x
  have h_norm_le : ‖x‖ ≤ Real.sqrt n * ‖x.ofLp‖ := by
    -- `‖x‖` is the L2 norm; `‖x.ofLp‖` is the sup norm.
    simpa using (euclidean_norm_le_sqrt_n_mul_pi_norm (n := n) x.ofLp)
  have h_rpow_le : ‖x‖ ^ m' ≤ (Real.sqrt n) ^ m' * ‖x.ofLp‖ ^ m' := by
    calc ‖x‖ ^ m'
        ≤ (Real.sqrt n * ‖x.ofLp‖) ^ m' := Real.rpow_le_rpow hx_nn h_norm_le hm'
      _ = (Real.sqrt n) ^ m' * ‖x.ofLp‖ ^ m' := by
          simpa using
            (Real.mul_rpow (x := Real.sqrt n) (y := ‖x.ofLp‖) (z := m')
              (Real.sqrt_nonneg _) (norm_nonneg _))
  have h_one_add :
      1 + ‖x‖ ^ m' ≤ (1 + (Real.sqrt n) ^ m') * (1 + ‖x.ofLp‖ ^ m') := by
    have h0 : 0 ≤ (Real.sqrt n) ^ m' := Real.rpow_nonneg (Real.sqrt_nonneg _) m'
    have h1 : 0 ≤ ‖x.ofLp‖ ^ m' := Real.rpow_nonneg (norm_nonneg _) m'
    -- `‖x‖^m' ≤ (√n)^m' * ‖x.ofLp‖^m'`, then `1 + ab ≤ (1+a)(1+b)`.
    calc
      1 + ‖x‖ ^ m' ≤ 1 + (Real.sqrt n) ^ m' * ‖x.ofLp‖ ^ m' := by gcongr
      _ ≤ (1 + (Real.sqrt n) ^ m') * (1 + ‖x.ofLp‖ ^ m') := by
            nlinarith [h0, h1]

  dsimp
  have hweight : ∀ x, |(if gaussianIsoProfile (u x) ^ 2 + eGradNorm u x ^ 2 > 0 then
      1 / Real.sqrt (gaussianIsoProfile (u x) ^ 2 + eGradNorm u x ^ 2) else 0)| ≤ B := by
    intro x
    simpa [u] using hB x s hs
  have hvel : |bobkovVelocity f s x| ≤ (Bq + 1) * (2 * CLu0 + n * Cu1 * CLu1 * 4) * (1 + ‖x‖ ^ m') :=
    h_vel x
  -- Convert to `‖x.ofLp‖` using `‖x‖ ≤ √n * ‖x.ofLp‖`.
  have hcoeff_nn :
      0 ≤ B * ((Bq + 1) * (2 * CLu0 + (n : ℝ) * Cu1 * CLu1 * 4)) := by positivity
  calc ‖bobkovVelocityWeightEuc f s x‖
      = ‖bobkovVelocity f s x *
          (if gaussianIsoProfile (u x) ^ 2 + eGradNorm u x ^ 2 > 0 then
            1 / Real.sqrt (gaussianIsoProfile (u x) ^ 2 + eGradNorm u x ^ 2) else 0)‖ := by
          simp [bobkovVelocityWeightEuc, bobkovWeightEuc, bobkovRadicandEuc, u]
    _ = |bobkovVelocity f s x| *
          |(if gaussianIsoProfile (u x) ^ 2 + eGradNorm u x ^ 2 > 0 then
              1 / Real.sqrt (gaussianIsoProfile (u x) ^ 2 + eGradNorm u x ^ 2) else 0)| := by
          rw [Real.norm_eq_abs, abs_mul]
    _ ≤ ((Bq + 1) * (2 * CLu0 + (n : ℝ) * Cu1 * CLu1 * 4) * (1 + ‖x‖ ^ m')) * B := by
          have hweightx :
              |if gaussianIsoProfile (u x) ^ 2 + eGradNorm u x ^ 2 > 0 then
                    1 / Real.sqrt (gaussianIsoProfile (u x) ^ 2 + eGradNorm u x ^ 2)
                  else 0| ≤ B :=
            hweight x
          have hvel_nn :
              0 ≤ (Bq + 1) * (2 * CLu0 + (n : ℝ) * Cu1 * CLu1 * 4) * (1 + ‖x‖ ^ m') := by positivity
          exact mul_le_mul hvel hweightx (abs_nonneg _) hvel_nn
    _ = B * ((Bq + 1) * (2 * CLu0 + (n : ℝ) * Cu1 * CLu1 * 4)) * (1 + ‖x‖ ^ m') := by
          ring
    _ ≤ B * ((Bq + 1) * (2 * CLu0 + (n : ℝ) * Cu1 * CLu1 * 4)) *
          ((1 + (Real.sqrt n) ^ m') * (1 + ‖x.ofLp‖ ^ m')) := by
          have := mul_le_mul_of_nonneg_left h_one_add hcoeff_nn
          simpa [mul_assoc] using this
    _ = Cfinal * (1 + ‖x.ofLp‖ ^ m') := by
          simp only [Cfinal]; ring

/-- For `t > 0`, there is a `gaussianMeasureEuc n`-integrable function dominating
`‖bobkovVelocityWeightEuc f s x‖` for almost every `x`, uniformly in `s ∈ Metric.ball t (t/2)`.
This is the domination needed to differentiate under the integral sign in the time variable. -/
lemma bobkovVelocityWeight_hbound_on_ball_of_iteratedFDeriv
    {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hball : BobkovTimeBallGrowthData f)
    (t : ℝ) (ht : 0 < t) :
    ∃ bound : GaussianSpaceEuc n → ℝ,
      Integrable bound (gaussianMeasureEuc n) ∧
        (∀ᵐ x ∂gaussianMeasureEuc n, ∀ s ∈ Metric.ball t (t / 2),
          ‖bobkovVelocityWeightEuc f s x‖ ≤ bound x) := by
  obtain ⟨C, m', hC_pos, hm'_nonneg, h_poly⟩ :=
    bobkovVelocityWeight_polyBound_on_ball_of_iteratedFDeriv (n := n) (f := f)
      hball t ht
  exact
    bobkovVelocityWeight_bound_on_ball (n := n) (f := f) t ht C m' hC_pos hm'_nonneg h_poly

end Gaussian
