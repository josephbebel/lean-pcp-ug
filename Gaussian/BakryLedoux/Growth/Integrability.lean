import Gaussian.Isoperimetry.GaussianIntegrability
import Gaussian.BakryLedoux.Arithmetic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-!
# Polynomial growth and Gaussian integrability for the Ornstein–Uhlenbeck semigroup

Bounds on the contraction parameter `ρ = e^{-t}`, chain-rule identities for the change of model
`toLp`/`ofLp`, differentiation under the Gaussian integral, Gaussian moments of `‖z‖^m`, and
polynomial-growth bounds for the affine combination `ρx + σz` and its Gaussian expectation.
-/

open Finset

namespace Gaussian
open ForMathlib

open OUParameterHelpers

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical

set_option maxHeartbeats 1000000


/-! ### Elementary bounds

Bounds on the Ornstein–Uhlenbeck parameters `ρ = e^{-t}` and `σ`, and on the polynomial
envelopes `1 + ‖x‖^m` used in the growth estimates for derivatives of the semigroup. -/

/-- The Ornstein–Uhlenbeck contraction parameter `ρ = e^{-t}` satisfies `0 < ρ ≤ 1` for `t > 0`. -/
lemma ou_rho_bounds {t : ℝ} (ht : 0 < t) : 0 < Real.exp (-t) ∧ Real.exp (-t) ≤ 1 := by
  constructor
  · exact Real.exp_pos _
  · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_of_lt ht))

/-- For `ρ = e^{-t}` with `t > 0`, `ρ^k ≤ 1` for every natural `k`. -/
lemma ou_rho_pow_le_one {t : ℝ} (ht : 0 < t) (k : ℕ) : Real.exp (-t) ^ k ≤ 1 := by
  have hρ := ou_rho_bounds ht
  exact pow_le_one₀ (le_of_lt hρ.1) hρ.2

/-- For `ρ = e^{-t}` with `t > 0`, `|ρ|^k ≤ 1` for every natural `k`. -/
lemma ou_rho_abs_pow_le_one {t : ℝ} (ht : 0 < t) (k : ℕ) : |Real.exp (-t)| ^ k ≤ 1 := by
  have hρ := ou_rho_bounds ht
  rw [abs_of_pos hρ.1]
  exact ou_rho_pow_le_one ht k

/-- Nonnegativity of `1 + ‖x‖^m` for real powers. -/
lemma one_add_norm_rpow_nonneg_of_nonneg {n : ℕ} (x : Fin n → ℝ) (m : ℝ) :
    0 ≤ 1 + ‖x‖^m := by
  exact add_nonneg zero_le_one (Real.rpow_nonneg (norm_nonneg x) m)

/-- Nonnegativity of the affine growth constant `1 + 2^m (|ρ|^m + |σ|^m)`. -/
lemma ou_affine_constant_nonneg (ρ σ m : ℝ) :
    0 ≤ 1 + 2^m * (|ρ|^m + |σ|^m) := by
  have h2m_nn : 0 ≤ (2 : ℝ) ^ m := Real.rpow_nonneg (by norm_num) m
  have hρm_nn : 0 ≤ |ρ|^m := Real.rpow_nonneg (abs_nonneg _) m
  have hσm_nn : 0 ≤ |σ|^m := Real.rpow_nonneg (abs_nonneg _) m
  exact add_nonneg (show (0 : ℝ) ≤ 1 by norm_num) (mul_nonneg h2m_nn (add_nonneg hρm_nn hσm_nn))

/-- Positivity of the affine growth constant `1 + 2^m (|ρ|^m + |σ|^m)`. -/
lemma ou_affine_constant_pos (ρ σ m : ℝ) :
    0 < 1 + 2^m * (|ρ|^m + |σ|^m) := by
  have hsum_nn : 0 ≤ |ρ| ^ m + |σ| ^ m := add_nonneg (Real.rpow_nonneg (abs_nonneg _) m)
    (Real.rpow_nonneg (abs_nonneg _) m)
  have hnn : 0 ≤ 2 ^ m * (|ρ| ^ m + |σ| ^ m) :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) m) hsum_nn
  exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (by
    simpa using Gaussian.Arithmetic.one_le_one_add hnn)

/-- `a ≤ a + 1`. -/
lemma self_le_self_add_one (a : ℝ) : a ≤ a + 1 := by
  exact le_add_of_nonneg_right (show (0 : ℝ) ≤ 1 by norm_num)

/-- If `0 ≤ a` and `1 ≤ b` then `a ≤ a * b`. -/
lemma le_mul_of_nonneg_of_one_le {a b : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) : a ≤ a * b := by
  calc a = a * 1 := by ring
    _ ≤ a * b := by exact mul_le_mul_of_nonneg_left hb ha

/-- If `0 ≤ a` and `1 ≤ b` then `a ≤ b * a`. -/
lemma le_mul_left_of_nonneg_of_one_le {a b : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) : a ≤ b * a := by
  simpa [mul_comm] using le_mul_of_nonneg_of_one_le ha hb

/-- `1 ≤ ∫ (1 + ‖z‖^m) dγⁿ` for the standard Gaussian product measure `γⁿ`. -/
lemma gaussian_integral_one_add_norm_rpow_ge_one {n : ℕ} {m : ℝ} (hm : 0 ≤ m) :
    (1 : ℝ) ≤
      ∫ z : Fin n → ℝ, (1 + ‖z‖ ^ m) ∂(MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
  let γn : Measure (Fin n → ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have hM_int : Integrable (fun z : Fin n → ℝ => (1 : ℝ) + ‖z‖ ^ m) γn := by
    simpa [one_mul] using
      (polynomial_times_gaussian_integrable (n := n) (C := (1 : ℝ)) (m := m) hm)
  have h_le : (fun _ : Fin n → ℝ => (1 : ℝ)) ≤ fun z : Fin n → ℝ => (1 : ℝ) + ‖z‖ ^ m := by
    intro z
    exact Gaussian.Arithmetic.one_le_one_add (Real.rpow_nonneg (norm_nonneg z) m)
  have h_int := MeasureTheory.integral_mono (integrable_const (1 : ℝ)) hM_int h_le
  simpa [γn, MeasureTheory.integral_const, MeasureTheory.probReal_univ] using h_int

/-- `a(1 + a^m) ≤ 1 + a + a^(m+1)` for `a > 0`. -/
lemma norm_mul_one_add_rpow_le_aux {a m : ℝ} (ha_pos : 0 < a) :
    a * (1 + a^m) ≤ 1 + a + a^(m + 1) := by
  have h2 : a * a^m = a^(m + 1) := by
    rw [mul_comm, ← Real.rpow_add_one (ne_of_gt ha_pos)]
  calc a * (1 + a^m) = a + a * a^m := by ring
    _ = a + a^(m + 1) := by rw [h2]
    _ ≤ 1 + (a + a^(m + 1)) := by
          exact le_add_of_nonneg_left (show (0 : ℝ) ≤ 1 by norm_num)
    _ = 1 + a + a^(m + 1) := by ring

/-- `1 + a + a^(m+1) ≤ 3(1 + a^(m+1))` for `a ≥ 0` and `m ≥ 0`. -/
lemma one_add_rpow_envelope_le_three_mul {a m : ℝ} (ha_nn : 0 ≤ a) (hm_nn : 0 ≤ m) :
    1 + a + a^(m + 1) ≤ 3 * (1 + a^(m + 1)) := by
  by_cases ha1 : a ≤ 1
  · have hpow_le : a ^ (m + 1) ≤ 1 := Real.rpow_le_one ha_nn ha1 (Gaussian.Arithmetic.add_one_nonneg hm_nn)
    have hsum_le_three : 1 + a + a ^ (m + 1) ≤ 3 := Gaussian.Arithmetic.one_add_add_le_three ha1 hpow_le
    have hone_le : (1 : ℝ) ≤ 1 + a ^ (m + 1) := Gaussian.Arithmetic.one_le_one_add (Real.rpow_nonneg ha_nn (m + 1))
    exact Gaussian.Arithmetic.le_three_mul_of_le_three hsum_le_three hone_le
  · push Not at ha1
    have hlin_le : a ≤ a ^ (m + 1) := by
      conv_lhs => rw [← Real.rpow_one a]
      exact Real.rpow_le_rpow_of_exponent_le (le_of_lt ha1) (Gaussian.Arithmetic.one_le_add_one hm_nn)
    calc 1 + a + a ^ (m + 1)
        ≤ 1 + a ^ (m + 1) + a ^ (m + 1) := by
          simpa [add_assoc, add_comm, add_left_comm] using
            add_le_add_left (add_le_add hlin_le (le_rfl : a ^ (m + 1) ≤ a ^ (m + 1))) 1
      _ = 1 + 2 * a ^ (m + 1) := by ring
      _ ≤ 3 * (1 + a ^ (m + 1)) :=
          Gaussian.Arithmetic.one_add_two_mul_le_three_mul_one_add (Real.rpow_nonneg ha_nn (m + 1))

/-- Convert a growth bound on `iteratedFDeriv` order `0` into a growth bound on values. -/
lemma growth_from_iteratedFDeriv_zero {n : ℕ} (g : (Fin n → ℝ) → ℝ) {C m : ℝ}
    (h : ∀ y, ‖iteratedFDeriv ℝ 0 g y‖ ≤ C * (1 + ‖y‖^m)) :
    ∀ y, ‖g y‖ ≤ C * (1 + ‖y‖^m) := by
  intro y
  simpa [norm_iteratedFDeriv_zero] using h y

/-- Monotonicity of multiplication by `|ρ|^j` on ℝ. -/
lemma abs_pow_mul_le_abs_pow_mul {ρ : ℝ} {j : ℕ} {a b : ℝ} (h : a ≤ b) :
    |ρ| ^ j * a ≤ |ρ| ^ j * b := by
  exact mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ |ρ| ^ j)

/-- If `y` is in the unit ball around `x`, then `‖y‖ ≤ ‖x‖ + 1`. -/
lemma norm_le_norm_add_one_of_mem_ball {n : ℕ} {x y : Fin n → ℝ}
    (hy : y ∈ Metric.ball x 1) :
    ‖y‖ ≤ ‖x‖ + 1 := by
  have hy_dist : dist y x < (1 : ℝ) := by simpa [Metric.mem_ball] using hy
  have hy_sub : ‖y - x‖ < (1 : ℝ) := by simpa [dist_eq_norm] using hy_dist
  have h_tri : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by
    simpa [add_sub_cancel] using (norm_add_le x (y - x))
  exact le_trans h_tri (add_le_add (le_rfl : ‖x‖ ≤ ‖x‖) (le_of_lt hy_sub))

/-- `1 ≤ |ρ|(‖x‖ + 1) + |σ| + 1`: the envelope constant of `ou_growth_constant_le_envelope` is at
least `1`. -/
lemma ou_aux_K_ge_one {n : ℕ} (ρ σ : ℝ) (x : Fin n → ℝ) :
    1 ≤ |ρ| * (‖x‖ + 1) + |σ| + 1 := by
  have h1 : 0 ≤ |ρ| * (‖x‖ + 1) := by positivity
  have h2 : 0 ≤ |σ| := abs_nonneg _
  have hsum_nn : 0 ≤ |ρ| * (‖x‖ + 1) + |σ| := add_nonneg h1 h2
  simpa [add_assoc, add_comm, add_left_comm] using Gaussian.Arithmetic.one_le_one_add hsum_nn

/-- Bound `ou_growth_constant ρ σ y` by a fixed envelope controlled by `x`
when `‖y‖ ≤ ‖x‖ + 1`. -/
lemma ou_growth_constant_le_envelope {n : ℕ} (ρ σ : ℝ) (x y : Fin n → ℝ)
    (hy : ‖y‖ ≤ ‖x‖ + 1) :
    ou_growth_constant ρ σ y ≤ |ρ| * (‖x‖ + 1) + |σ| + 1 := by
  have hρ_nn : 0 ≤ |ρ| := abs_nonneg _
  simp only [ou_growth_constant]
  have hmul : |ρ| * ‖y‖ ≤ |ρ| * (‖x‖ + 1) := mul_le_mul_of_nonneg_left hy hρ_nn
  have hsum : |ρ| * ‖y‖ + |σ| ≤ |ρ| * (‖x‖ + 1) + |σ| := by
    simpa [add_comm, add_left_comm, add_assoc] using add_le_add_right hmul |σ|
  simpa [add_comm, add_left_comm, add_assoc] using add_le_add_right hsum 1

/-- Version of `ou_path_norm_bound` with an arbitrary envelope `K`. -/
lemma ou_path_norm_bound_with_envelope {n : ℕ} (ρ σ : ℝ) (y z : Fin n → ℝ) {K : ℝ}
    (hK : ou_growth_constant ρ σ y ≤ K) :
    ‖ρ • y + σ • z‖ ≤ K * (1 + ‖z‖) := by
  have h1 : ‖ρ • y + σ • z‖ ≤ ou_growth_constant ρ σ y * (1 + ‖z‖) :=
    ou_path_norm_bound ρ σ y z
  have hz : 0 ≤ 1 + ‖z‖ := by positivity
  exact le_trans h1 (mul_le_mul_of_nonneg_right hK hz)

/-- `z ↦ C(1 + ‖z‖^m)` is integrable against the standard Gaussian product measure, for `m ≥ 0`. -/
lemma integrable_const_mul_one_add_norm_rpow {n : ℕ} (C m : ℝ) (hm : 0 ≤ m) :
    Integrable (fun z : Fin n → ℝ => C * (1 + ‖z‖^m))
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
  exact polynomial_times_gaussian_integrable C m hm

/-- Chain-rule identity for `iteratedFDeriv` of composition with `toLp`. -/
lemma iteratedFDeriv_comp_toLp_eq {n : ℕ} {k : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf : ContDiff ℝ k f) (y : Fin n → ℝ) :
    iteratedFDeriv ℝ k (fun z => f (WithLp.toLp 2 z)) y =
      (iteratedFDeriv ℝ k f (WithLp.toLp 2 y)).compContinuousLinearMap
        (fun _ =>
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap) := by
  let L : (Fin n → ℝ) →L[ℝ] GaussianSpaceEuc n :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap
  have hL_eq : (fun z => f (WithLp.toLp 2 z)) = f ∘ L := rfl
  rw [hL_eq]
  simpa [L] using
    (ContinuousLinearMap.iteratedFDeriv_comp_right L hf y le_rfl)

/-- Chain-rule identity for `iteratedFDeriv` of composition with `ofLp`. -/
lemma iteratedFDeriv_comp_ofLp_eq {n : ℕ} {k : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf : ContDiff ℝ k f) (x : GaussianSpaceEuc n) :
    iteratedFDeriv ℝ k (fun z : GaussianSpaceEuc n => f z.ofLp) x =
      (iteratedFDeriv ℝ k f x.ofLp).compContinuousLinearMap
        (fun _ =>
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).toContinuousLinearMap) := by
  let L : GaussianSpaceEuc n →L[ℝ] (Fin n → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).toContinuousLinearMap
  have hL_eq : (fun z : GaussianSpaceEuc n => f z.ofLp) = f ∘ L := rfl
  rw [hL_eq]
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right L hf x le_rfl]
  rfl

/-! ### Spatial differentiation under the Gaussian integral

Differentiation in `x` of integrals `∫ F(x, z) dγ(z)` against the Gaussian measure `γ`, from
`hasFDerivAt_integral_of_dominated_of_fderiv_le` with a polynomial dominating function. -/

/-- Spatial differentiation under the Gaussian integral with polynomial growth bounds.

Let `F'(x, z)` be the derivative of `x ↦ F(x, z)` for `x` in the ball of radius `ε` around `x₀`,
bounded there by `C(1 + ‖z‖^m)`, and let `F(x, ·)` be continuous with `F(x₀, ·)` integrable and
`F'(x₀, ·)` continuous. Then `x ↦ ∫ F(x, z) dγ(z)` has derivative `∫ F'(x₀, z) dγ(z)` at `x₀`.

It is the Fréchet-derivative analogue of `hasDerivAt_gaussianIntegral_of_polynomial_growth`. -/
lemma hasFDerivAt_gaussianIntegral_spatial_polynomial_growth {n : ℕ}
    (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (F' : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] ℝ)
    (x₀ : Fin n → ℝ) (ε C m : ℝ)
    (hε_pos : 0 < ε) (hm_nn : 0 ≤ m)
    -- Continuity and measurability
    (hF_cont : ∀ x, Continuous (F x ·))
    (hF_int_at_x₀ : Integrable (F x₀ ·)
        (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))
    (hF'_cont : Continuous (fun z => F' x₀ z))
    -- Derivative bound (polynomial growth, uniform in x near x₀)
    (h_bound : ∀ z x, x ∈ Metric.ball x₀ ε → ‖F' x z‖ ≤ C * (1 + ‖z‖^m))
    -- Derivative exists
    (h_diff : ∀ z x, x ∈ Metric.ball x₀ ε → HasFDerivAt (F · z) (F' x z) x) :
    let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    HasFDerivAt (fun x => ∫ z, F x z ∂γn) (∫ z, F' x₀ z ∂γn) x₀ := by
  intro γn
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x₀ hε_pos)
  -- Condition 1: F(x,·) is AEStronglyMeasurable for x near x₀
  · filter_upwards [Metric.ball_mem_nhds x₀ hε_pos] with x _hx
    exact (hF_cont x).aestronglyMeasurable
  -- Condition 2: F(x₀,·) is integrable
  · exact hF_int_at_x₀
  -- Condition 3: F'(x₀,·) is AEStronglyMeasurable
  · exact hF'_cont.aestronglyMeasurable
  -- Condition 4: ‖F'(x,z)‖ ≤ bound(z) uniformly for x ∈ ball(x₀, ε)
  · filter_upwards with z
    intro x hx
    exact h_bound z x hx
  -- Condition 5: polynomial × Gaussian is integrable
  · exact polynomial_times_gaussian_integrable C m hm_nn
  -- Condition 6: HasFDerivAt for each z and x near x₀
  · filter_upwards with z
    intro x hx
    exact h_diff z x hx

/-! ### Gaussian moments

Gaussian moments of norms are integrable on the product Gaussian measure space
`(Fin n → ℝ, γⁿ)`. -/

/-- Gaussian moments of the sup norm are finite: `‖z‖^m` is integrable against `γⁿ` for `m ≥ 0`.

The sup norm is at most the Euclidean norm, whose moments are integrable by
`integrable_norm_rpow_gaussianMeasureEuc`. -/
lemma gaussian_moment_norm_rpow_finite' {n : ℕ} {m : ℝ} (hm : 0 ≤ m) :
    Integrable (fun z : Fin n → ℝ => ‖z‖^m)
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
  let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  -- the sup norm is at most the Euclidean norm
  have h_sup_le_l2 : ∀ z : Fin n → ℝ, ‖z‖ ≤ Real.sqrt (∑ i, (z i)^2) := fun z => by
    by_cases hn : n = 0
    · subst hn; simp only [Pi.norm_def, Finset.univ_eq_empty, Finset.sup_eq_bot_of_isEmpty,
        bot_eq_zero', NNReal.coe_zero, Finset.sum_empty, sqrt_zero, le_refl]
    · rw [Pi.norm_def]
      have h_sum_nn : 0 ≤ ∑ i : Fin n, (z i)^2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
      have h_sqrt_nn : 0 ≤ Real.sqrt (∑ i : Fin n, (z i)^2) := Real.sqrt_nonneg _
      have h_sup_le : Finset.univ.sup (fun i => ‖z i‖₊) ≤ ⟨Real.sqrt (∑ i, (z i)^2), h_sqrt_nn⟩ := by
        apply Finset.sup_le
        intro i _
        have h_single_le : (z i)^2 ≤ ∑ j : Fin n, (z j)^2 :=
          Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        change (‖z i‖₊ : ℝ) ≤ Real.sqrt (∑ j : Fin n, (z j)^2)
        have h_abs : |z i| ≤ Real.sqrt (∑ j : Fin n, (z j)^2) := by
          calc
            |z i| ≤ Real.sqrt ((z i)^2) := by
              simp only [sqrt_sq_eq_abs, Std.le_refl]
            _ ≤ Real.sqrt (∑ j : Fin n, (z j)^2) := Real.sqrt_le_sqrt h_single_le
        simpa [Real.norm_eq_abs] using h_abs
      have h_sup_le_real :
          (↑(Finset.univ.sup fun i => ‖z i‖₊) : ℝ) ≤
            (↑(⟨Real.sqrt (∑ i : Fin n, (z i)^2), h_sqrt_nn⟩ : NNReal) : ℝ) := by
        exact_mod_cast h_sup_le
      simpa [NNReal.coe_mk] using h_sup_le_real
  have h_l2_int : Integrable (fun z : Fin n → ℝ => (Real.sqrt (∑ i, (z i)^2))^m) γn := by
    have h_eq : (fun z : Fin n → ℝ => (Real.sqrt (∑ i, (z i)^2))^m) =
        (fun z => ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin n))‖^m) := by
      ext z
      congr 1
      rw [EuclideanSpace.norm_eq]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [Real.norm_eq_abs, sq_abs]
    rw [h_eq]
    have h_transfer : Integrable (fun x : GaussianSpaceEuc n => ‖x‖^m) (gaussianMeasureEuc n) :=
      integrable_norm_rpow_gaussianMeasureEuc hm
    have h_meas_eq : gaussianMeasureEuc n =
        γn.map (MeasurableEquiv.toLp (p := 2) (Fin n → ℝ)) := by
      simp only [gaussianMeasureEuc, gaussianPiEuclidean, γn]
    rw [h_meas_eq] at h_transfer
    exact h_transfer.comp_measurable (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable
  -- dominate the integrand by the Euclidean version
  refine Integrable.mono' h_l2_int ?_ ?_
  · have h_cont : Continuous (fun z : Fin n → ℝ => ‖z‖^m) := by
      apply Continuous.rpow_const continuous_norm
      intro z; right; exact hm
    exact h_cont.aestronglyMeasurable
  · filter_upwards with z
    have h1 : ‖‖z‖^m‖ = ‖z‖^m := Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    have h2 : (Real.sqrt (∑ i, (z i)^2))^m ≥ 0 := Real.rpow_nonneg (Real.sqrt_nonneg _) _
    rw [h1]
    exact Real.rpow_le_rpow (norm_nonneg _) (h_sup_le_l2 z) hm

/-- The expected value of `1 + ‖z‖^m` under Gaussian measure is finite. -/
lemma gaussian_expectation_one_add_norm_rpow_finite' {n : ℕ} {m : ℝ} (hm : 0 ≤ m) :
    Integrable (fun z : Fin n → ℝ => 1 + ‖z‖^m)
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) :=
  (integrable_const 1).add (gaussian_moment_norm_rpow_finite' hm)

/-! ### Bounds for the affine combination `ρx + σz`

Bounds on `‖ρx + σz‖^m`, used to carry polynomial growth through the Ornstein–Uhlenbeck integral
`P_t f(x) = ∫ f(ρx + σz) dγ(z)`. -/

/-- Triangle inequality for the affine combination: `‖ρx + σz‖ ≤ |ρ| * ‖x‖ + |σ| * ‖z‖`. -/
lemma norm_ou_affine_le {n : ℕ} (ρ σ : ℝ) (x z : Fin n → ℝ) :
    ‖fun i => ρ * x i + σ * z i‖ ≤ |ρ| * ‖x‖ + |σ| * ‖z‖ := by
  calc ‖fun i => ρ * x i + σ * z i‖
      = ‖ρ • x + σ • z‖ := by
        congr 1
    _ ≤ ‖ρ • x‖ + ‖σ • z‖ := norm_add_le _ _
    _ = |ρ| * ‖x‖ + |σ| * ‖z‖ := by simp only [norm_smul, Real.norm_eq_abs]

/-- Polynomial growth of the affine combination:
`1 + ‖ρx + σz‖^m ≤ (1 + 2^m (|ρ|^m + |σ|^m)) (1 + ‖x‖^m) (1 + ‖z‖^m)` for `m ≥ 0`. -/
lemma one_add_norm_ou_affine_rpow_le {n : ℕ} (ρ σ : ℝ) (x z : Fin n → ℝ) (m : ℝ) (hm : 0 ≤ m) :
    1 + ‖fun i => ρ * x i + σ * z i‖^m ≤
      (1 + 2^m * (|ρ|^m + |σ|^m)) * (1 + ‖x‖^m) * (1 + ‖z‖^m) := by
  set y := fun i => ρ * x i + σ * z i
  have h_norm_y : ‖y‖ ≤ |ρ| * ‖x‖ + |σ| * ‖z‖ := norm_ou_affine_le ρ σ x z
  have h1 : ‖y‖^m ≤ (|ρ| * ‖x‖ + |σ| * ‖z‖)^m :=
    Real.rpow_le_rpow (norm_nonneg _) h_norm_y hm
  have h2 : (|ρ| * ‖x‖ + |σ| * ‖z‖)^m ≤ 2^m * ((|ρ| * ‖x‖)^m + (|σ| * ‖z‖)^m) :=
    add_rpow_le_two_rpow_mul_add_rpow hm (by positivity) (by positivity)
  have h3 : (|ρ| * ‖x‖)^m = |ρ|^m * ‖x‖^m := Real.mul_rpow (abs_nonneg _) (norm_nonneg _)
  have h4 : (|σ| * ‖z‖)^m = |σ|^m * ‖z‖^m := Real.mul_rpow (abs_nonneg _) (norm_nonneg _)
  have h5 : ‖y‖^m ≤ 2^m * (|ρ|^m * ‖x‖^m + |σ|^m * ‖z‖^m) := by
    calc ‖y‖^m ≤ (|ρ| * ‖x‖ + |σ| * ‖z‖)^m := h1
      _ ≤ 2^m * ((|ρ| * ‖x‖)^m + (|σ| * ‖z‖)^m) := h2
      _ = 2^m * (|ρ|^m * ‖x‖^m + |σ|^m * ‖z‖^m) := by rw [h3, h4]
  set C := 1 + 2^m * (|ρ|^m + |σ|^m)
  have h2m_nn : 0 ≤ (2:ℝ)^m := Real.rpow_nonneg (by norm_num) m
  have hρm_nn : 0 ≤ |ρ|^m := Real.rpow_nonneg (abs_nonneg _) m
  have hσm_nn : 0 ≤ |σ|^m := Real.rpow_nonneg (abs_nonneg _) m
  have hsum_nn : 0 ≤ |ρ|^m + |σ|^m := add_nonneg hρm_nn hσm_nn
  have hmul_nn : 0 ≤ 2^m * (|ρ|^m + |σ|^m) := mul_nonneg h2m_nn hsum_nn
  have h_one_le_C : 1 ≤ C := by
    simpa [C] using Gaussian.Arithmetic.one_le_one_add hmul_nn
  have h_sum_le_C : 2^m * (|ρ|^m + |σ|^m) ≤ C := by
    have h : 2^m * (|ρ|^m + |σ|^m) ≤ 1 + 2^m * (|ρ|^m + |σ|^m) :=
      le_add_of_nonneg_left (show (0 : ℝ) ≤ 1 by norm_num)
    simp only [le_add_iff_nonneg_left, zero_le_one, C]
  have h_rho_le_C : 2^m * |ρ|^m ≤ C := by
    have hρ_le_sum : |ρ|^m ≤ |ρ|^m + |σ|^m := le_add_of_nonneg_right hσm_nn
    have hρmul_le : 2^m * |ρ|^m ≤ 2^m * (|ρ|^m + |σ|^m) :=
      mul_le_mul_of_nonneg_left hρ_le_sum h2m_nn
    exact le_trans hρmul_le h_sum_le_C
  have h_sigma_le_C : 2^m * |σ|^m ≤ C := by
    have hσ_le_sum : |σ|^m ≤ |ρ|^m + |σ|^m := le_add_of_nonneg_left hρm_nn
    have hσmul_le : 2^m * |σ|^m ≤ 2^m * (|ρ|^m + |σ|^m) :=
      mul_le_mul_of_nonneg_left hσ_le_sum h2m_nn
    exact le_trans hσmul_le h_sum_le_C
  have hxm : 0 ≤ ‖x‖^m := Real.rpow_nonneg (norm_nonneg _) m
  have hzm : 0 ≤ ‖z‖^m := Real.rpow_nonneg (norm_nonneg _) m
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) h_one_le_C
  calc 1 + ‖y‖^m
      ≤ 1 + 2^m * (|ρ|^m * ‖x‖^m + |σ|^m * ‖z‖^m) :=
        by simpa [add_comm, add_left_comm, add_assoc] using add_le_add_left h5 (1 : ℝ)
    _ = 1 + 2^m * |ρ|^m * ‖x‖^m + 2^m * |σ|^m * ‖z‖^m := by ring
    _ ≤ C + C * ‖x‖^m + C * ‖z‖^m := by
        have h2' : 2^m * |ρ|^m * ‖x‖^m ≤ C * ‖x‖^m := mul_le_mul_of_nonneg_right h_rho_le_C hxm
        have h3' : 2^m * |σ|^m * ‖z‖^m ≤ C * ‖z‖^m := mul_le_mul_of_nonneg_right h_sigma_le_C hzm
        have hsum : 2 ^ m * |ρ| ^ m * ‖x‖ ^ m + 2 ^ m * |σ| ^ m * ‖z‖ ^ m ≤
            C * ‖x‖ ^ m + C * ‖z‖ ^ m := add_le_add h2' h3'
        have hsum' : 1 + (2 ^ m * |ρ| ^ m * ‖x‖ ^ m + 2 ^ m * |σ| ^ m * ‖z‖ ^ m) ≤
            1 + (C * ‖x‖ ^ m + C * ‖z‖ ^ m) := add_le_add_right hsum 1
        have h1_to_C : 1 + (C * ‖x‖ ^ m + C * ‖z‖ ^ m) ≤ C + (C * ‖x‖ ^ m + C * ‖z‖ ^ m) :=
          by
            simpa [add_comm, add_left_comm, add_assoc] using
              add_le_add_right h_one_le_C (C * ‖x‖ ^ m + C * ‖z‖ ^ m)
        have hL : 1 + 2 ^ m * |ρ| ^ m * ‖x‖ ^ m + 2 ^ m * |σ| ^ m * ‖z‖ ^ m =
            1 + (2 ^ m * |ρ| ^ m * ‖x‖ ^ m + 2 ^ m * |σ| ^ m * ‖z‖ ^ m) := by ring
        rw [hL]
        exact le_trans hsum' (by
          simpa [add_assoc, add_left_comm, add_comm] using h1_to_C)
    _ ≤ C + C * ‖x‖^m + C * ‖z‖^m + C * ‖x‖^m * ‖z‖^m := by
        have hprod_nn : 0 ≤ C * ‖x‖ ^ m * ‖z‖ ^ m :=
          mul_nonneg (mul_nonneg (le_of_lt hC_pos) hxm) hzm
        simpa [add_assoc, add_left_comm, add_comm] using
          (le_add_of_nonneg_right hprod_nn :
            C + C * ‖x‖ ^ m + C * ‖z‖ ^ m ≤
              C + C * ‖x‖ ^ m + C * ‖z‖ ^ m + C * ‖x‖ ^ m * ‖z‖ ^ m)
    _ = C * (1 + ‖x‖^m) * (1 + ‖z‖^m) := by ring

/-- Gaussian expectation bound for the affine combination: with `K = 1 + 2^m (|ρ|^m + |σ|^m)`,
`E[1 + ‖ρx + σZ‖^m] ≤ K (1 + ‖x‖^m) E[1 + ‖Z‖^m]` for `Z` standard Gaussian and `m ≥ 0`. -/
lemma gaussian_expectation_ou_affine_polynomial_bound {n : ℕ} (ρ σ : ℝ) (x : Fin n → ℝ)
    (m : ℝ) (hm : 0 ≤ m) :
    ∫ z, (1 + ‖fun i => ρ * x i + σ * z i‖^m)
      ∂(MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) ≤
    (1 + 2^m * (|ρ|^m + |σ|^m)) * (1 + ‖x‖^m) *
      (∫ z, (1 + ‖z‖^m) ∂(MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))) := by
  let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  set C := 1 + 2^m * (|ρ|^m + |σ|^m)
  have h_pointwise : ∀ w : Fin n → ℝ, 1 + ‖fun i => ρ * x i + σ * w i‖^m ≤ C * (1 + ‖x‖^m) * (1 + ‖w‖^m) :=
    fun w => one_add_norm_ou_affine_rpow_le ρ σ x w m hm
  have h_lhs_int : Integrable (fun w => 1 + ‖fun i => ρ * x i + σ * w i‖^m) γn := by
    have h_cont : Continuous (fun w : Fin n → ℝ => 1 + ‖fun i => ρ * x i + σ * w i‖^m) := by
      apply Continuous.add continuous_const
      apply Continuous.rpow_const
      · apply Continuous.norm
        exact continuous_pi (fun i => Continuous.add continuous_const (Continuous.mul continuous_const (continuous_apply i)))
      · intro _; right; exact hm
    have h2m_nn : 0 ≤ (2:ℝ)^m := Real.rpow_nonneg (by norm_num) m
    have hρm_nn : 0 ≤ |ρ|^m := Real.rpow_nonneg (abs_nonneg _) m
    have hσm_nn : 0 ≤ |σ|^m := Real.rpow_nonneg (abs_nonneg _) m
    have hC_nn : 0 ≤ C := by
      simpa [C] using ou_affine_constant_nonneg ρ σ m
    have hxm_nn : 0 ≤ 1 + ‖x‖^m := one_add_norm_rpow_nonneg_of_nonneg x m
    have hCx_nn : 0 ≤ C * (1 + ‖x‖^m) := mul_nonneg hC_nn hxm_nn
    refine Integrable.mono' (integrable_const_mul_one_add_norm_rpow (n := n) (C * (1 + ‖x‖^m)) m hm)
      h_cont.aestronglyMeasurable ?_
    filter_upwards with w
    have h_nonneg : 0 ≤ 1 + ‖fun i => ρ * x i + σ * w i‖^m := by
      exact one_add_norm_rpow_nonneg_of_nonneg (fun i => ρ * x i + σ * w i) m
    rw [Real.norm_of_nonneg h_nonneg]
    exact h_pointwise w
  have h_rhs_int : Integrable (fun w => C * (1 + ‖x‖^m) * (1 + ‖w‖^m)) γn :=
    integrable_const_mul_one_add_norm_rpow (n := n) (C * (1 + ‖x‖^m)) m hm
  calc ∫ w, (1 + ‖fun i => ρ * x i + σ * w i‖^m) ∂γn
      ≤ ∫ w, C * (1 + ‖x‖^m) * (1 + ‖w‖^m) ∂γn :=
        MeasureTheory.integral_mono h_lhs_int h_rhs_int h_pointwise
    _ = C * (1 + ‖x‖^m) * ∫ w, (1 + ‖w‖^m) ∂γn := by
        simp only [← smul_eq_mul]
        rw [← integral_smul]


end Gaussian

