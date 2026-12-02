import Gaussian.Borell.RtPath.FormulaHelpers
import Gaussian.RobustBorell.Lipschitz.ExpSq
import Gaussian.RobustBorell.Lipschitz.ExpSqEuc
import Gaussian.Measure.Notation
import Gaussian.Bivariate.MarginalTransfer

namespace Gaussian.RobustBorell

open Classical
open BigOperators Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

/-!
# Weight moment bound (reduction to a one-dimensional exp-square moment)

This file bounds the weight moment used in the one-function Borell derivative lower bound.
Under the `ρ`-correlated Gaussian measure, `E_ρ[exp(β Q(v(X), v(Y), ρ))]` is at most the
exp-square moment `E_γ[exp(λ v²/2)]` with `λ = 2β/(1-ρ)` (`weight_moment_bound_reduction`), and
the latter is bounded explicitly (`weight_moment_bound`) when `v` is `L`-Lipschitz in the
Euclidean metric with median `M` and `λ L² < 1`.

The Lipschitz constant of `v_t = Φ⁻¹(P_t f)` is bounded in a separate file.
-/

section

variable {n : ℕ} {ρ β : ℝ}

/-- The `ρ`-correlated Gaussian measure on pairs `(X, Y)`, as `n` independent copies of the
bivariate Gaussian with correlation `ρ`. -/
private abbrev μbiv (n : ℕ) (ρ : ℝ) : Measure (Fin n → ℝ × ℝ) :=
  Measure.pi (fun _ : Fin n => bivariateGaussian ρ)

/-- The first component `X` of a sample of `μbiv n ρ`. -/
private abbrev X (xy : Fin n → ℝ × ℝ) : Fin n → ℝ := fun i => (xy i).1
/-- The second component `Y` of a sample of `μbiv n ρ`. -/
private abbrev Y (xy : Fin n → ℝ × ℝ) : Fin n → ℝ := fun i => (xy i).2

private lemma measurable_X : Measurable (X (n := n)) :=
  Measurable.of_eval (fun i => measurable_fst.comp (measurable_pi_apply i))

private lemma measurable_Y : Measurable (Y (n := n)) :=
  Measurable.of_eval (fun i => measurable_snd.comp (measurable_pi_apply i))

/-- A coarse upper bound on the quadratic form `Q` when `0 ≤ ρ < 1`. -/
lemma quadraticFormQ_le_add_sq_div (v w ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    quadraticFormQ v w ρ ≤ (v ^ 2 + w ^ 2) / (2 * (1 - ρ)) := by
  have hρ1' : ρ ≠ 1 := ne_of_lt hρ1
  have hden_pos : 0 < 2 * (1 - ρ ^ 2) := by
    have : ρ ^ 2 < 1 := by nlinarith
    nlinarith
  have hden_nonneg : 0 ≤ 2 * (1 - ρ ^ 2) := le_of_lt hden_pos

  -- `2 * |v*w| ≤ v^2 + w^2`
  have hmul_abs : 2 * |v * w| ≤ v ^ 2 + w ^ 2 := by
    have h := two_mul_le_add_sq (|v|) (|w|)
    simpa [abs_mul, sq_abs, pow_two, mul_assoc, mul_left_comm, mul_comm] using h

  -- `-2*ρ*v*w ≤ ρ*(v^2+w^2)`
  have hcross : -2 * ρ * v * w ≤ ρ * (v ^ 2 + w ^ 2) := by
    have hneg_le_abs : -(v * w) ≤ |v * w| := by simpa using (neg_le_abs (v * w))
    have h1 : -2 * ρ * v * w ≤ 2 * ρ * |v * w| := by
      have hpos : 0 ≤ 2 * ρ := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left hneg_le_abs hpos
      have hL : (2 * ρ) * (-(v * w)) = -2 * ρ * v * w := by ring
      have hR : (2 * ρ) * |v * w| = 2 * ρ * |v * w| := by ring
      simpa [hL, hR] using hmul
    have h2 : 2 * ρ * |v * w| ≤ ρ * (v ^ 2 + w ^ 2) := by
      have hpos : 0 ≤ ρ := hρ0
      have := mul_le_mul_of_nonneg_left hmul_abs hpos
      simpa [mul_add, mul_assoc, mul_left_comm, mul_comm] using this
    exact le_trans h1 h2

  -- Numerator bound.
  have hnum :
      v ^ 2 + w ^ 2 - 2 * ρ * v * w ≤ (1 + ρ) * (v ^ 2 + w ^ 2) := by
    calc
      v ^ 2 + w ^ 2 - 2 * ρ * v * w
          = (v ^ 2 + w ^ 2) + (-2 * ρ * v * w) := by ring
      _ ≤ (v ^ 2 + w ^ 2) + ρ * (v ^ 2 + w ^ 2) := by gcongr
      _ = (1 + ρ) * (v ^ 2 + w ^ 2) := by ring

  -- Divide by the positive denominator and simplify `((1+ρ)/(1-ρ^2)) = 1/(1-ρ)`.
  have hdiv :
      (v ^ 2 + w ^ 2 - 2 * ρ * v * w) / (2 * (1 - ρ ^ 2))
        ≤ ((1 + ρ) * (v ^ 2 + w ^ 2)) / (2 * (1 - ρ ^ 2)) :=
    div_le_div_of_nonneg_right hnum hden_nonneg
  have hcancel :
      ((1 + ρ) * (v ^ 2 + w ^ 2)) / (2 * (1 - ρ ^ 2)) =
        (v ^ 2 + w ^ 2) / (2 * (1 - ρ)) := by
    have h1ρ : (1 + ρ) ≠ 0 := by linarith [hρ0, hρ1]
    set s : ℝ := v ^ 2 + w ^ 2
    have hden : 2 * (1 - ρ ^ 2) = (1 + ρ) * (2 * (1 - ρ)) := by ring
    calc
      ((1 + ρ) * s) / (2 * (1 - ρ ^ 2)) = ((1 + ρ) * s) / ((1 + ρ) * (2 * (1 - ρ))) := by
        simp [hden]
      _ = s / (2 * (1 - ρ)) := by
        simpa [mul_assoc] using (mul_div_mul_left s (2 * (1 - ρ)) h1ρ)
      _ = (v ^ 2 + w ^ 2) / (2 * (1 - ρ)) := by simp [s]

  unfold quadraticFormQ
  exact (hdiv.trans_eq hcancel)

/-- A sharper decomposition of `Q` into a `(v-w)^2` part and a `v^2+w^2` part.

This is the identity

`v^2 + w^2 - 2ρvw = (1-ρ)(v^2+w^2) + ρ (v-w)^2`

and after division by `2(1-ρ^2) = 2(1-ρ)(1+ρ)` it yields

`Q(v,w,ρ) ≤ (v-w)^2/(2(1-ρ)) + (v^2+w^2)/(2(1+ρ))`

using `ρ/(1+ρ) ≤ 1` for `0 ≤ ρ`.
-/
lemma quadraticFormQ_le_diff_sq_div_add_sq_div
    (v w ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    quadraticFormQ v w ρ ≤ (v - w) ^ 2 / (2 * (1 - ρ)) + (v ^ 2 + w ^ 2) / (2 * (1 + ρ)) := by
  have hρ1' : ρ ≠ 1 := ne_of_lt hρ1
  have h1ρ_pos : 0 < 1 + ρ := by linarith [hρ0]
  have h1ρ_ne : 1 + ρ ≠ 0 := ne_of_gt h1ρ_pos
  have h1mρ_pos : 0 < 1 - ρ := sub_pos.2 hρ1
  have h1mρ_ne : 1 - ρ ≠ 0 := ne_of_gt h1mρ_pos

  have hnum :
      v ^ 2 + w ^ 2 - 2 * ρ * v * w = (1 - ρ) * (v ^ 2 + w ^ 2) + ρ * (v - w) ^ 2 := by
    ring

  have hden :
      (2 * (1 - ρ ^ 2) : ℝ) = (2 * (1 - ρ)) * (1 + ρ) := by
    ring

  unfold quadraticFormQ
  rw [hnum, hden]
  -- Split the sum in the numerator.
  have :
      ((1 - ρ) * (v ^ 2 + w ^ 2) + ρ * (v - w) ^ 2) / ((2 * (1 - ρ)) * (1 + ρ)) =
        ((1 - ρ) * (v ^ 2 + w ^ 2)) / ((2 * (1 - ρ)) * (1 + ρ)) +
          (ρ * (v - w) ^ 2) / ((2 * (1 - ρ)) * (1 + ρ)) := by
    simp [add_div]
  rw [this]

  -- simplify the first term by cancelling `(1-ρ)`
  have hfirst :
      ((1 - ρ) * (v ^ 2 + w ^ 2)) / ((2 * (1 - ρ)) * (1 + ρ)) =
        (v ^ 2 + w ^ 2) / (2 * (1 + ρ)) := by
    have h :
        ((1 - ρ) * (v ^ 2 + w ^ 2)) / ((2 * (1 - ρ)) * (1 + ρ)) =
          (v ^ 2 + w ^ 2) / (2 * (1 + ρ)) := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        (mul_div_mul_left (v ^ 2 + w ^ 2) (2 * (1 + ρ)) h1mρ_ne)
    exact h

  -- bound the second term using `ρ/(1+ρ) ≤ 1`
  have hsecond :
      (ρ * (v - w) ^ 2) / ((2 * (1 - ρ)) * (1 + ρ)) ≤ (v - w) ^ 2 / (2 * (1 - ρ)) := by
    have hρfrac : ρ / (1 + ρ) ≤ (1 : ℝ) := by
      have : ρ ≤ 1 + ρ := by linarith
      exact (div_le_one h1ρ_pos).2 this
    have hL :
        (ρ * (v - w) ^ 2) / ((2 * (1 - ρ)) * (1 + ρ)) =
          (ρ / (1 + ρ)) * ((v - w) ^ 2 / (2 * (1 - ρ))) := by
      field_simp [h1ρ_ne, h1mρ_ne]
    rw [hL]
    have hbase_nonneg : 0 ≤ (v - w) ^ 2 / (2 * (1 - ρ)) := by
      have hnum_nn : 0 ≤ (v - w) ^ 2 := sq_nonneg _
      have hden_nn : 0 ≤ (2 * (1 - ρ) : ℝ) := by nlinarith [h1mρ_pos.le]
      exact div_nonneg hnum_nn hden_nn
    have := mul_le_mul_of_nonneg_right hρfrac hbase_nonneg
    simpa [one_mul] using this

  have hsum_le :
      ((1 - ρ) * (v ^ 2 + w ^ 2)) / ((2 * (1 - ρ)) * (1 + ρ)) +
          (ρ * (v - w) ^ 2) / ((2 * (1 - ρ)) * (1 + ρ))
        ≤ (v ^ 2 + w ^ 2) / (2 * (1 + ρ)) + (v - w) ^ 2 / (2 * (1 - ρ)) := by
    have := add_le_add (le_of_eq hfirst) hsecond
    simpa [add_comm, add_left_comm, add_assoc] using this
  have hR :
      (v ^ 2 + w ^ 2) / (2 * (1 + ρ)) + (v - w) ^ 2 / (2 * (1 - ρ)) =
        (v - w) ^ 2 / (2 * (1 - ρ)) + (v ^ 2 + w ^ 2) / (2 * (1 + ρ)) := by
    ring
  simpa [hR] using hsum_le

/-- Pointwise bound of the weight by one-dimensional exp-square terms: for `0 ≤ ρ < 1` and
`β ≥ 0`, `exp(β Q(v,w,ρ)) ≤ (exp(λ v²/2) + exp(λ w²/2)) / 2` with `λ = 2β/(1-ρ)`. -/
lemma exp_mul_quadraticFormQ_le_avg_exp_sq {v w ρ β : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hβ : 0 ≤ β) :
    Real.exp (β * quadraticFormQ v w ρ) ≤
      (Real.exp ((2 * β / (1 - ρ)) * v ^ 2 / 2) + Real.exp ((2 * β / (1 - ρ)) * w ^ 2 / 2)) / 2 := by
  have hρ1' : ρ ≠ 1 := ne_of_lt hρ1
  have hden_pos : 0 < 1 - ρ := sub_pos.2 hρ1
  have hQ : quadraticFormQ v w ρ ≤ (v ^ 2 + w ^ 2) / (2 * (1 - ρ)) :=
    quadraticFormQ_le_add_sq_div v w ρ hρ0 hρ1
  have hβQ :
      β * quadraticFormQ v w ρ ≤ β * ((v ^ 2 + w ^ 2) / (2 * (1 - ρ))) :=
    mul_le_mul_of_nonneg_left hQ hβ
  have hexp1 : Real.exp (β * quadraticFormQ v w ρ) ≤
      Real.exp (β * ((v ^ 2 + w ^ 2) / (2 * (1 - ρ)))) :=
    Real.exp_le_exp.2 hβQ
  -- Split exponential of sum.
  have hsplit :
      Real.exp (β * ((v ^ 2 + w ^ 2) / (2 * (1 - ρ)))) =
        Real.exp ((β / (1 - ρ)) * v ^ 2 / 2) * Real.exp ((β / (1 - ρ)) * w ^ 2 / 2) := by
    have : β * ((v ^ 2 + w ^ 2) / (2 * (1 - ρ))) =
        (β / (1 - ρ)) * v ^ 2 / 2 + (β / (1 - ρ)) * w ^ 2 / 2 := by
      field_simp [hρ1']
    simp [this, Real.exp_add]
  -- AM–GM: `a * b ≤ (a² + b²) / 2`
  have hAMGM :
      Real.exp ((β / (1 - ρ)) * v ^ 2 / 2) * Real.exp ((β / (1 - ρ)) * w ^ 2 / 2) ≤
        (Real.exp ((β / (1 - ρ)) * v ^ 2 / 2) ^ 2 +
            Real.exp ((β / (1 - ρ)) * w ^ 2 / 2) ^ 2) / 2 := by
    set a : ℝ := Real.exp ((β / (1 - ρ)) * v ^ 2 / 2)
    set b : ℝ := Real.exp ((β / (1 - ρ)) * w ^ 2 / 2)
    have hab : a * b ≤ (a ^ 2 + b ^ 2) / 2 := by
      have h := two_mul_le_add_sq a b
      have h2 : (0 : ℝ) < 2 := by norm_num
      have h' : (a * b) * 2 ≤ a ^ 2 + b ^ 2 := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using h
      exact (le_div_iff₀ h2).2 h'
    simpa [a, b] using hab

  -- Rewrite squares of exponentials.
  have hsqv :
      Real.exp ((β / (1 - ρ)) * v ^ 2 / 2) ^ 2 = Real.exp ((2 * β / (1 - ρ)) * v ^ 2 / 2) := by
    set a : ℝ := (β / (1 - ρ)) * v ^ 2 / 2
    calc
      Real.exp a ^ 2 = Real.exp a * Real.exp a := by simp [pow_two]
      _ = Real.exp (a + a) := by simp [Real.exp_add]
      _ = Real.exp (2 * a) := by ring_nf
      _ = Real.exp ((2 * β / (1 - ρ)) * v ^ 2 / 2) := by
            simp [a, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
  have hsqw :
      Real.exp ((β / (1 - ρ)) * w ^ 2 / 2) ^ 2 = Real.exp ((2 * β / (1 - ρ)) * w ^ 2 / 2) := by
    set a : ℝ := (β / (1 - ρ)) * w ^ 2 / 2
    calc
      Real.exp a ^ 2 = Real.exp a * Real.exp a := by simp [pow_two]
      _ = Real.exp (a + a) := by simp [Real.exp_add]
      _ = Real.exp (2 * a) := by ring_nf
      _ = Real.exp ((2 * β / (1 - ρ)) * w ^ 2 / 2) := by
            simp [a, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

  calc
    Real.exp (β * quadraticFormQ v w ρ)
        ≤ Real.exp (β * ((v ^ 2 + w ^ 2) / (2 * (1 - ρ)))) := hexp1
    _ = Real.exp ((β / (1 - ρ)) * v ^ 2 / 2) * Real.exp ((β / (1 - ρ)) * w ^ 2 / 2) := by
          simp [hsplit]
    _ ≤ (Real.exp ((β / (1 - ρ)) * v ^ 2 / 2) ^ 2 +
          Real.exp ((β / (1 - ρ)) * w ^ 2 / 2) ^ 2) / 2 := hAMGM
    _ = (Real.exp ((2 * β / (1 - ρ)) * v ^ 2 / 2) +
          Real.exp ((2 * β / (1 - ρ)) * w ^ 2 / 2)) / 2 := by
          simp [hsqv, hsqw]

/-! ### Integral-level reduction under the correlated Gaussian measure -/

private lemma gaussianExpectation_fst_eq_integral {ρ : ℝ} {φ : (Fin n → ℝ) → ℝ}
    (hφ : Integrable φ (γn n)) :
    gaussianExpectation (n := n) ρ (fun x _y => φ x) = ∫ x, φ x ∂(γn n) := by
  classical
  let μ : Measure (Fin n → ℝ × ℝ) := μbiv n ρ
  have hX_ae : AEMeasurable (X (n := n)) μ := (measurable_X (n := n)).aemeasurable
  have hmap : μ.map (X (n := n)) = γn n := by
    simpa [μbiv, γn, X] using bivariateGaussian_X_marginal n ρ
  have hφ_as : AEStronglyMeasurable φ (μ.map (X (n := n))) := by
    have : Integrable φ (μ.map (X (n := n))) := by simpa [hmap] using hφ
    exact this.aestronglyMeasurable
  have :
      (∫ xy : Fin n → ℝ × ℝ, φ (X (n := n) xy) ∂μ) = ∫ x, φ x ∂(γn n) := by
    have := (MeasureTheory.integral_map hX_ae hφ_as).symm
    simpa [hmap] using this
  simpa [gaussianExpectation, μbiv, X, Y, μ] using this

private lemma gaussianExpectation_snd_eq_integral {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    {φ : (Fin n → ℝ) → ℝ} (hφ : Integrable φ (γn n)) :
    gaussianExpectation (n := n) ρ (fun _x y => φ y) = ∫ x, φ x ∂(γn n) := by
  classical
  let μ : Measure (Fin n → ℝ × ℝ) := μbiv n ρ
  have hY_ae : AEMeasurable (Y (n := n)) μ := (measurable_Y (n := n)).aemeasurable
  have hmap : μ.map (Y (n := n)) = γn n := by
    simpa [μbiv, γn, Y] using bivariateGaussian_Y_marginal n ρ hρ
  have hφ_as : AEStronglyMeasurable φ (μ.map (Y (n := n))) := by
    have : Integrable φ (μ.map (Y (n := n))) := by simpa [hmap] using hφ
    exact this.aestronglyMeasurable
  have :
      (∫ xy : Fin n → ℝ × ℝ, φ (Y (n := n) xy) ∂μ) = ∫ x, φ x ∂(γn n) := by
    have := (MeasureTheory.integral_map hY_ae hφ_as).symm
    simpa [hmap] using this
  simpa [gaussianExpectation, μbiv, X, Y, μ] using this

/-- **Weight moment reduction.** For `0 < ρ < 1`, `β ≥ 0` and `v` `L`-Lipschitz in the Euclidean
metric with median `M` and `λ L² < 1` (`λ = 2β/(1-ρ)`), the `ρ`-correlated weight moment
`E_ρ[exp(β Q(v(X), v(Y), ρ))]` is at most `E_γ[exp(λ v²/2)]`. -/
theorem weight_moment_bound_reduction
    (hρ : 0 < ρ ∧ ρ < 1) (hβ : 0 ≤ β)
    (v : (Fin n → ℝ) → ℝ) (L : ℝ) (hL : 0 < L)
    (hv_lip_euc :
      LipschitzWith ⟨L, hL.le⟩ (fun x : GaussianSpaceEuc n => v x.ofLp))
    (M : ℝ)
    (h_median_le :
      (1 / 2 : ENNReal) ≤ (γn n) {x | v x ≤ M})
    (h_median_ge :
      (1 / 2 : ENNReal) ≤ (γn n) {x | v x ≥ M})
    (hlam : (2 * β / (1 - ρ)) * L ^ 2 < 1) :
    gaussianExpectation (n := n) ρ (fun x y => Real.exp (β * quadraticFormQ (v x) (v y) ρ)) ≤
      ∫ x, Real.exp ((2 * β / (1 - ρ)) * (v x) ^ 2 / 2) ∂(γn n) := by
  classical
  have hρ0 : 0 ≤ ρ := le_of_lt hρ.1
  have hρ1 : ρ < 1 := hρ.2
  set lam : ℝ := 2 * β / (1 - ρ) with hlam_def
  have hv_meas : Measurable v := by
    -- `v` is measurable because `x ↦ v x.ofLp` is continuous and `toLp` is measurable.
    let e : (Fin n → ℝ) ≃ᵐ GaussianSpaceEuc n := euclideanToCoord n
    have hvE_meas : Measurable (fun x : GaussianSpaceEuc n => v x.ofLp) :=
      hv_lip_euc.continuous.measurable
    have : Measurable (fun y : Fin n → ℝ => v ((e y).ofLp)) := hvE_meas.comp e.measurable
    simpa [e, euclideanToCoord] using this

  -- Integrability of the 1D exp-square term.
  have h1_int :
      Integrable (fun x : Fin n → ℝ => Real.exp (lam * (v x) ^ 2 / 2)) (γn n) := by
    -- Use the Euclidean/L2 Lipschitz bound (the paper's metric) and a change of variables.
    have hlam0' : 0 ≤ lam := by
      have hnum : 0 ≤ 2 * β := by nlinarith
      have hden : 0 < 1 - ρ := sub_pos.2 hρ1
      exact (div_nonneg hnum hden.le)
    let e : (Fin n → ℝ) ≃ᵐ GaussianSpaceEuc n := euclideanToCoord n
    let μe : Measure (GaussianSpaceEuc n) := gaussianMeasureEuc n
    let vE : GaussianSpaceEuc n → ℝ := fun x => v x.ofLp
    have hvE_meas : Measurable vE := hv_lip_euc.continuous.measurable
    have hmed_le_e :
        (1 / 2 : ENNReal) ≤ μe {x | vE x ≤ M} := by
      have hμ : μe = (γn n).map e := gaussianMeasureEuc_eq_map n
      have hA_meas : MeasurableSet {x : GaussianSpaceEuc n | vE x ≤ M} := by
        simpa [Set.preimage, Set.mem_Iic, vE] using (hvE_meas measurableSet_Iic)
      have hpre :
          e ⁻¹' {x : GaussianSpaceEuc n | vE x ≤ M} = {y : Fin n → ℝ | v y ≤ M} := by
        ext y
        simp [vE, e, euclideanToCoord]
      simpa [hμ, Measure.map_apply e.measurable hA_meas, hpre] using h_median_le
    have hmed_ge_e :
        (1 / 2 : ENNReal) ≤ μe {x | vE x ≥ M} := by
      have hμ : μe = (γn n).map e := gaussianMeasureEuc_eq_map n
      have hA_meas : MeasurableSet {x : GaussianSpaceEuc n | vE x ≥ M} := by
        simpa [Set.preimage, Set.mem_Ici, vE] using (hvE_meas measurableSet_Ici)
      have hpre :
          e ⁻¹' {x : GaussianSpaceEuc n | vE x ≥ M} = {y : Fin n → ℝ | v y ≥ M} := by
        ext y
        simp [vE, e, euclideanToCoord]
      simpa [hμ, Measure.map_apply e.measurable hA_meas, hpre] using h_median_ge
    have hInt_e :
        Integrable (fun x : GaussianSpaceEuc n => Real.exp (lam * (vE x) ^ 2 / 2)) μe :=
      DerivativeLowerBound.LipschitzExpSqEuc.lipschitz_exp_sq_integrable_gaussianMeasureEuc
        (n := n) (v := vE) (L := L) hL hvE_meas hv_lip_euc (M := M)
        hmed_le_e hmed_ge_e lam hlam0' (by simpa [lam, hlam_def] using hlam)
    -- Transfer integrability back to the coordinate model.
    have hμ : μe = (γn n).map e := gaussianMeasureEuc_eq_map n
    simpa [hμ, vE, e, euclideanToCoord] using (by
      rw [hμ] at hInt_e
      have hback :=
        (MeasureTheory.integrable_map_equiv e
          (g := fun x : GaussianSpaceEuc n => Real.exp (lam * (vE x) ^ 2 / 2))).1 hInt_e
      change Integrable
        (fun x : Fin n → ℝ =>
          Real.exp (lam * (v (WithLp.ofLp (WithLp.toLp (p := 2) x))) ^ 2 / 2)) (γn n) at hback
      simpa [WithLp.ofLp_toLp] using hback)

  -- A.e. pointwise bound by a sum of X-only and Y-only terms.
  let A2 : (Fin n → ℝ × ℝ) → ℝ := fun xy => Real.exp (lam * (v (X (n := n) xy)) ^ 2 / 2)
  let B2 : (Fin n → ℝ × ℝ) → ℝ := fun xy => Real.exp (lam * (v (Y (n := n) xy)) ^ 2 / 2)

  have hA2_int : Integrable A2 (μbiv n ρ) := by
    have hγ :
        Integrable (fun x : Fin n → ℝ => Real.exp (lam * (v x) ^ 2 / 2))
          (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
      simpa [γn] using h1_int
    have := integrable_comp_X_of_integrable (n := n) (ρ := ρ)
      (φ := fun x : Fin n → ℝ => Real.exp (lam * (v x) ^ 2 / 2)) hγ
    simpa [A2, X] using this

  have hB2_int : Integrable B2 (μbiv n ρ) := by
    have hγ :
        Integrable (fun x : Fin n → ℝ => Real.exp (lam * (v x) ^ 2 / 2))
          (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
      simpa [γn] using h1_int
    have := integrable_comp_Y_of_integrable (n := n) (ρ := ρ) hρ
      (φ := fun x : Fin n → ℝ => Real.exp (lam * (v x) ^ 2 / 2)) hγ
    simpa [B2, Y] using this

  have hdom_int : Integrable (fun xy => (A2 xy + B2 xy) / 2) (μbiv n ρ) := by
    have hsum : Integrable (fun xy => A2 xy + B2 xy) (μbiv n ρ) := hA2_int.add hB2_int
    simpa [div_eq_mul_inv] using hsum.mul_const (1 / 2 : ℝ)

  have hpoint :
      ∀ xy, Real.exp (β * quadraticFormQ (v (X (n := n) xy)) (v (Y (n := n) xy)) ρ) ≤
        (A2 xy + B2 xy) / 2 := by
    intro xy
    have :=
      exp_mul_quadraticFormQ_le_avg_exp_sq (v := v (X (n := n) xy)) (w := v (Y (n := n) xy))
        (ρ := ρ) (β := β) hρ0 hρ1 hβ
    simpa [A2, B2, lam, hlam_def, mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv] using this

  -- Integrate the pointwise inequality.
  have h_integral_le :
      gaussianExpectation (n := n) ρ (fun x y => Real.exp (β * quadraticFormQ (v x) (v y) ρ))
        ≤ gaussianExpectation (n := n) ρ (fun x y => (Real.exp (lam * (v x) ^ 2 / 2) +
            Real.exp (lam * (v y) ^ 2 / 2)) / 2) := by
    simp [gaussianExpectation]
    have h_left_int :
        Integrable
          (fun xy : Fin n → ℝ × ℝ =>
            Real.exp (β * quadraticFormQ (v (X (n := n) xy)) (v (Y (n := n) xy)) ρ))
          (μbiv n ρ) := by
      have hX_meas : Measurable (X (n := n)) := measurable_X (n := n)
      have hY_meas : Measurable (Y (n := n)) := measurable_Y (n := n)
      have hQ_meas :
          Measurable fun xy : Fin n → ℝ × ℝ =>
            quadraticFormQ (v (X (n := n) xy)) (v (Y (n := n) xy)) ρ := by
        unfold quadraticFormQ
        have hXv : Measurable fun xy : Fin n → ℝ × ℝ => v (X (n := n) xy) := hv_meas.comp hX_meas
        have hYv : Measurable fun xy : Fin n → ℝ × ℝ => v (Y (n := n) xy) := hv_meas.comp hY_meas
        fun_prop
      have hf_meas :
          AEStronglyMeasurable
            (fun xy : Fin n → ℝ × ℝ =>
              Real.exp (β * quadraticFormQ (v (X (n := n) xy)) (v (Y (n := n) xy)) ρ))
            (μbiv n ρ) := by
        have hmul : Measurable fun xy : Fin n → ℝ × ℝ =>
            β * quadraticFormQ (v (X (n := n) xy)) (v (Y (n := n) xy)) ρ := by
          exact measurable_const.mul hQ_meas
        exact (Real.measurable_exp.comp hmul).aestronglyMeasurable
      have hbound :
          ∀ᵐ xy ∂(μbiv n ρ),
            ‖Real.exp (β * quadraticFormQ (v (X (n := n) xy)) (v (Y (n := n) xy)) ρ)‖ ≤
              (A2 xy + B2 xy) / 2 := by
        refine ae_of_all _ (fun xy => ?_)
        have := hpoint xy
        simpa [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)] using this
      exact Integrable.mono' hdom_int hf_meas hbound
    have h_right_int :
        Integrable
          (fun xy : Fin n → ℝ × ℝ =>
            (Real.exp (lam * (v (X (n := n) xy)) ^ 2 / 2) +
              Real.exp (lam * (v (Y (n := n) xy)) ^ 2 / 2)) / 2)
          (μbiv n ρ) := by
      simpa [A2, B2] using hdom_int
    refine MeasureTheory.integral_mono h_left_int h_right_int ?_
    intro xy
    simpa [X, Y] using hpoint xy

  -- Evaluate the RHS using marginals: it is exactly the 1D exp-square integral.
  have h_rhs :
      gaussianExpectation (n := n) ρ (fun x y =>
          (Real.exp (lam * (v x) ^ 2 / 2) + Real.exp (lam * (v y) ^ 2 / 2)) / 2) =
        ∫ x, Real.exp (lam * (v x) ^ 2 / 2) ∂(γn n) := by
    have hx :
        gaussianExpectation (n := n) ρ (fun x _y => Real.exp (lam * (v x) ^ 2 / 2)) =
          ∫ x, Real.exp (lam * (v x) ^ 2 / 2) ∂(γn n) := by
      refine gaussianExpectation_fst_eq_integral (n := n) (ρ := ρ)
        (φ := fun x => Real.exp (lam * (v x) ^ 2 / 2)) ?_
      simpa using h1_int
    have hy :
        gaussianExpectation (n := n) ρ (fun _x y => Real.exp (lam * (v y) ^ 2 / 2)) =
          ∫ x, Real.exp (lam * (v x) ^ 2 / 2) ∂(γn n) := by
      refine gaussianExpectation_snd_eq_integral (n := n) (ρ := ρ) hρ
        (φ := fun x => Real.exp (lam * (v x) ^ 2 / 2)) ?_
      simpa using h1_int
    let μ : Measure (Fin n → ℝ × ℝ) := μbiv n ρ
    have hA_int :
        Integrable (fun xy : Fin n → ℝ × ℝ => Real.exp (lam * (v (X (n := n) xy)) ^ 2 / 2)) μ := by
      simpa [μ, A2] using hA2_int
    have hB_int :
        Integrable (fun xy : Fin n → ℝ × ℝ => Real.exp (lam * (v (Y (n := n) xy)) ^ 2 / 2)) μ := by
      simpa [μ, B2] using hB2_int
    calc
      gaussianExpectation (n := n) ρ (fun x y =>
          (Real.exp (lam * (v x) ^ 2 / 2) + Real.exp (lam * (v y) ^ 2 / 2)) / 2)
          = (∫ xy : Fin n → ℝ × ℝ,
              (Real.exp (lam * (v (X (n := n) xy)) ^ 2 / 2) +
                  Real.exp (lam * (v (Y (n := n) xy)) ^ 2 / 2)) / 2 ∂μ) := by
              simp [gaussianExpectation, μbiv, μ]
      _ = ((∫ xy : Fin n → ℝ × ℝ,
              Real.exp (lam * (v (X (n := n) xy)) ^ 2 / 2) +
                Real.exp (lam * (v (Y (n := n) xy)) ^ 2 / 2) ∂μ) / 2) := by
              simp [div_eq_mul_inv, integral_mul_const]
      _ = (((∫ xy : Fin n → ℝ × ℝ, Real.exp (lam * (v (X (n := n) xy)) ^ 2 / 2) ∂μ) +
              (∫ xy : Fin n → ℝ × ℝ, Real.exp (lam * (v (Y (n := n) xy)) ^ 2 / 2) ∂μ)) / 2) := by
              simp [MeasureTheory.integral_add hA_int hB_int]
      _ = ((gaussianExpectation (n := n) ρ (fun x _y => Real.exp (lam * (v x) ^ 2 / 2)) +
              gaussianExpectation (n := n) ρ (fun _x y => Real.exp (lam * (v y) ^ 2 / 2))) / 2) := by
              have hfst :
                  gaussianExpectation (n := n) ρ (fun x _y => Real.exp (lam * (v x) ^ 2 / 2)) =
                    ∫ xy : Fin n → ℝ × ℝ,
                      Real.exp (lam * (v (fun i => (xy i).1)) ^ 2 / 2) ∂μ := by
                simp [gaussianExpectation, μbiv, μ]
              have hsnd :
                  gaussianExpectation (n := n) ρ (fun _x y => Real.exp (lam * (v y) ^ 2 / 2)) =
                    ∫ xy : Fin n → ℝ × ℝ,
                      Real.exp (lam * (v (fun i => (xy i).2)) ^ 2 / 2) ∂μ := by
                simp [gaussianExpectation, μbiv, μ]
              have hXeq :
                  (∫ xy : Fin n → ℝ × ℝ, Real.exp (lam * (v (X (n := n) xy)) ^ 2 / 2) ∂μ) =
                    ∫ xy : Fin n → ℝ × ℝ, Real.exp (lam * (v (fun i => (xy i).1)) ^ 2 / 2) ∂μ := by
                rfl
              have hYeq :
                  (∫ xy : Fin n → ℝ × ℝ, Real.exp (lam * (v (Y (n := n) xy)) ^ 2 / 2) ∂μ) =
                    ∫ xy : Fin n → ℝ × ℝ, Real.exp (lam * (v (fun i => (xy i).2)) ^ 2 / 2) ∂μ := by
                rfl
              rw [hfst, hsnd, hXeq, hYeq]
      _ = (∫ x, Real.exp (lam * (v x) ^ 2 / 2) ∂(γn n) +
            ∫ x, Real.exp (lam * (v x) ^ 2 / 2) ∂(γn n)) / 2 := by
              simp [hx, hy]
      _ = ∫ x, Real.exp (lam * (v x) ^ 2 / 2) ∂(γn n) := by ring

  simpa [h_rhs, hlam_def] using h_integral_le.trans_eq h_rhs

/-!
### Integrability for reverse-Hölder `MemLp` hypotheses

The reverse-Hölder step of the derivative lower bound needs `MemLp` hypotheses for weights of the
form `(exp(-Q))^{-r}`. Unfolding the `MemLp` definition, this is equivalent to integrability of
`exp(β Q)` with `β = r/(1-r)`, which follows from the domination argument of
`weight_moment_bound_reduction`.
-/

/-- `exp(β Q(v(X), v(Y), ρ))` is integrable under the correlated Gaussian measure, under the same
Lipschitz + median assumptions as `weight_moment_bound_reduction`. -/
theorem integrable_exp_mul_quadraticFormQ
    (hρ : 0 < ρ ∧ ρ < 1) (hβ : 0 ≤ β)
    (v : (Fin n → ℝ) → ℝ) (L : ℝ) (hL : 0 < L)
    (hv_lip_euc :
      LipschitzWith ⟨L, hL.le⟩ (fun x : GaussianSpaceEuc n => v x.ofLp))
    (M : ℝ)
    (h_median_le : (1 / 2 : ENNReal) ≤ (γn n) {x | v x ≤ M})
    (h_median_ge : (1 / 2 : ENNReal) ≤ (γn n) {x | v x ≥ M})
    (hlam : (2 * β / (1 - ρ)) * L ^ 2 < 1) :
    Integrable
      (fun xy : Fin n → ℝ × ℝ =>
        Real.exp (β * quadraticFormQ (v (fun i => (xy i).1)) (v (fun i => (xy i).2)) ρ))
      (Measure.pi (fun _ : Fin n => bivariateGaussian ρ)) := by
  classical
  have hv_meas : Measurable v := by
    -- `v` is measurable because `x ↦ v x.ofLp` is continuous and `toLp` is measurable.
    let e : (Fin n → ℝ) ≃ᵐ GaussianSpaceEuc n := euclideanToCoord n
    have hvE_meas : Measurable (fun x : GaussianSpaceEuc n => v x.ofLp) :=
      hv_lip_euc.continuous.measurable
    have : Measurable (fun y : Fin n → ℝ => v ((e y).ofLp)) := hvE_meas.comp e.measurable
    simpa [e, euclideanToCoord] using this
  let μ : Measure (Fin n → ℝ × ℝ) := μbiv n ρ
  have hμ : μ = Measure.pi (fun _ : Fin n => bivariateGaussian ρ) := rfl
  have hX :
      (fun xy : Fin n → ℝ × ℝ => v (X (n := n) xy)) =
        (fun xy : Fin n → ℝ × ℝ => v (fun i => (xy i).1)) := by
    funext xy; rfl
  have hY :
      (fun xy : Fin n → ℝ × ℝ => v (Y (n := n) xy)) =
        (fun xy : Fin n → ℝ × ℝ => v (fun i => (xy i).2)) := by
    funext xy; rfl
  have hXY :
      (fun xy : Fin n → ℝ × ℝ =>
          Real.exp (β * quadraticFormQ (v (X (n := n) xy)) (v (Y (n := n) xy)) ρ)) =
        (fun xy : Fin n → ℝ × ℝ =>
          Real.exp (β * quadraticFormQ (v (fun i => (xy i).1)) (v (fun i => (xy i).2)) ρ)) := by
    funext xy; rfl

  have hρ0 : 0 ≤ ρ := le_of_lt hρ.1
  have hρ1 : ρ < 1 := hρ.2
  set lam : ℝ := 2 * β / (1 - ρ) with hlam_def

  -- Integrability of the 1D exp-square term.
  have h1_int :
      Integrable (fun x : Fin n → ℝ => Real.exp (lam * (v x) ^ 2 / 2)) (γn n) := by
    -- Use the Euclidean/L2 Lipschitz bound (the paper's metric) and a change of variables.
    have hlam0' : 0 ≤ lam := by
      have hnum : 0 ≤ 2 * β := by nlinarith
      have hden : 0 < 1 - ρ := sub_pos.2 hρ1
      exact div_nonneg hnum hden.le
    let e : (Fin n → ℝ) ≃ᵐ GaussianSpaceEuc n := euclideanToCoord n
    let μe : Measure (GaussianSpaceEuc n) := gaussianMeasureEuc n
    let vE : GaussianSpaceEuc n → ℝ := fun x => v x.ofLp
    have hvE_meas : Measurable vE := hv_lip_euc.continuous.measurable
    have hmed_le_e : (1 / 2 : ENNReal) ≤ μe {x | vE x ≤ M} := by
      have hμe : μe = (γn n).map e := gaussianMeasureEuc_eq_map n
      have hA_meas : MeasurableSet {x : GaussianSpaceEuc n | vE x ≤ M} := by
        simpa [Set.preimage, Set.mem_Iic, vE] using (hvE_meas measurableSet_Iic)
      have hpre :
          e ⁻¹' {x : GaussianSpaceEuc n | vE x ≤ M} = {y : Fin n → ℝ | v y ≤ M} := by
        ext y
        simp [vE, e, euclideanToCoord]
      simpa [hμe, Measure.map_apply e.measurable hA_meas, hpre] using h_median_le
    have hmed_ge_e : (1 / 2 : ENNReal) ≤ μe {x | vE x ≥ M} := by
      have hμe : μe = (γn n).map e := gaussianMeasureEuc_eq_map n
      have hA_meas : MeasurableSet {x : GaussianSpaceEuc n | vE x ≥ M} := by
        simpa [Set.preimage, Set.mem_Ici, vE] using (hvE_meas measurableSet_Ici)
      have hpre :
          e ⁻¹' {x : GaussianSpaceEuc n | vE x ≥ M} = {y : Fin n → ℝ | v y ≥ M} := by
        ext y
        simp [vE, e, euclideanToCoord]
      simpa [hμe, Measure.map_apply e.measurable hA_meas, hpre] using h_median_ge
    have hInt_e :
        Integrable (fun x : GaussianSpaceEuc n => Real.exp (lam * (vE x) ^ 2 / 2)) μe :=
      DerivativeLowerBound.LipschitzExpSqEuc.lipschitz_exp_sq_integrable_gaussianMeasureEuc
        (n := n) (v := vE) (L := L) hL hvE_meas hv_lip_euc (M := M) hmed_le_e hmed_ge_e lam
        hlam0' (by simpa [lam, hlam_def] using hlam)
    have hμe : μe = (γn n).map e := gaussianMeasureEuc_eq_map n
    -- Transfer integrability back to the coordinate model.
    simpa [hμe, vE, e, euclideanToCoord] using (by
      rw [hμe] at hInt_e
      have hback :=
        (MeasureTheory.integrable_map_equiv e
          (g := fun x : GaussianSpaceEuc n => Real.exp (lam * (vE x) ^ 2 / 2))).1 hInt_e
      change Integrable
        (fun x : Fin n → ℝ =>
          Real.exp (lam * (v (WithLp.ofLp (WithLp.toLp (p := 2) x))) ^ 2 / 2)) (γn n) at hback
      simpa [WithLp.ofLp_toLp] using hback)

  -- Dominating integrable function (X-only + Y-only sum).
  let A2 : (Fin n → ℝ × ℝ) → ℝ := fun xy => Real.exp (lam * (v (X (n := n) xy)) ^ 2 / 2)
  let B2 : (Fin n → ℝ × ℝ) → ℝ := fun xy => Real.exp (lam * (v (Y (n := n) xy)) ^ 2 / 2)

  have hA2_int : Integrable A2 (μbiv n ρ) := by
    have hγ :
        Integrable (fun x : Fin n → ℝ => Real.exp (lam * (v x) ^ 2 / 2))
          (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
      simpa [γn] using h1_int
    have := integrable_comp_X_of_integrable (n := n) (ρ := ρ)
      (φ := fun x : Fin n → ℝ => Real.exp (lam * (v x) ^ 2 / 2)) hγ
    simpa [A2, X] using this

  have hB2_int : Integrable B2 (μbiv n ρ) := by
    have hγ :
        Integrable (fun x : Fin n → ℝ => Real.exp (lam * (v x) ^ 2 / 2))
          (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
      simpa [γn] using h1_int
    have := integrable_comp_Y_of_integrable (n := n) (ρ := ρ) hρ
      (φ := fun x : Fin n → ℝ => Real.exp (lam * (v x) ^ 2 / 2)) hγ
    simpa [B2, Y] using this

  have hdom_int : Integrable (fun xy => (A2 xy + B2 xy) / 2) (μbiv n ρ) := by
    have hsum : Integrable (fun xy => A2 xy + B2 xy) (μbiv n ρ) := hA2_int.add hB2_int
    simpa [div_eq_mul_inv] using hsum.mul_const (1 / 2 : ℝ)

  have hpoint :
      ∀ xy, Real.exp (β * quadraticFormQ (v (X (n := n) xy)) (v (Y (n := n) xy)) ρ) ≤
        (A2 xy + B2 xy) / 2 := by
    intro xy
    have :=
      exp_mul_quadraticFormQ_le_avg_exp_sq (v := v (X (n := n) xy)) (w := v (Y (n := n) xy))
        (ρ := ρ) (β := β) hρ0 hρ1 hβ
    simpa [A2, B2, lam, hlam_def, mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv] using this

  have hX_meas : Measurable (X (n := n)) := measurable_X (n := n)
  have hY_meas : Measurable (Y (n := n)) := measurable_Y (n := n)
  have hQ_meas :
      Measurable fun xy : Fin n → ℝ × ℝ =>
        quadraticFormQ (v (X (n := n) xy)) (v (Y (n := n) xy)) ρ := by
    unfold quadraticFormQ
    have hXv : Measurable fun xy : Fin n → ℝ × ℝ => v (X (n := n) xy) := hv_meas.comp hX_meas
    have hYv : Measurable fun xy : Fin n → ℝ × ℝ => v (Y (n := n) xy) := hv_meas.comp hY_meas
    fun_prop
  have hf_meas :
      AEStronglyMeasurable
        (fun xy : Fin n → ℝ × ℝ =>
          Real.exp (β * quadraticFormQ (v (X (n := n) xy)) (v (Y (n := n) xy)) ρ))
        (μbiv n ρ) := by
    have hmul : Measurable fun xy : Fin n → ℝ × ℝ =>
        β * quadraticFormQ (v (X (n := n) xy)) (v (Y (n := n) xy)) ρ := by
      exact measurable_const.mul hQ_meas
    exact (Real.measurable_exp.comp hmul).aestronglyMeasurable

  -- Domination by the integrable RHS.
  have hbound :
      ∀ᵐ xy ∂(μbiv n ρ),
        ‖Real.exp (β * quadraticFormQ (v (X (n := n) xy)) (v (Y (n := n) xy)) ρ)‖ ≤
          (A2 xy + B2 xy) / 2 := by
    refine ae_of_all _ (fun xy => ?_)
    have h0 :
        0 ≤ Real.exp (β * quadraticFormQ (v (X (n := n) xy)) (v (Y (n := n) xy)) ρ) := by
      exact Real.exp_nonneg _
    have hle := hpoint xy
    simpa [Real.norm_eq_abs, abs_of_nonneg h0] using hle

  have hfinal :
      Integrable
        (fun xy : Fin n → ℝ × ℝ =>
          Real.exp (β * quadraticFormQ (v (X (n := n) xy)) (v (Y (n := n) xy)) ρ)) μ :=
    Integrable.mono' hdom_int hf_meas hbound
  simpa [hμ, hXY] using hfinal

/-- **Weight moment bound.** Under the hypotheses of `weight_moment_bound_reduction`, with
`λ = 2β/(1-ρ)`,
`E_ρ[exp(β Q(v(X), v(Y), ρ))] ≤ (2 / sqrt(1 - λL²)) · exp(λ M² / (2(1 - λL²)))`. -/
theorem weight_moment_bound
    (hρ : 0 < ρ ∧ ρ < 1) (hβ : 0 ≤ β)
    (v : (Fin n → ℝ) → ℝ) (L : ℝ) (hL : 0 < L)
    (hv_lip_euc :
      LipschitzWith ⟨L, hL.le⟩ (fun x : GaussianSpaceEuc n => v x.ofLp))
    (M : ℝ)
    (h_median_le :
      (1 / 2 : ENNReal) ≤ (γn n) {x | v x ≤ M})
    (h_median_ge :
      (1 / 2 : ENNReal) ≤ (γn n) {x | v x ≥ M})
    (hlam : (2 * β / (1 - ρ)) * L ^ 2 < 1) :
    gaussianExpectation (n := n) ρ (fun x y => Real.exp (β * quadraticFormQ (v x) (v y) ρ)) ≤
      (2 / Real.sqrt (1 - (2 * β / (1 - ρ)) * L ^ 2)) *
        Real.exp ((2 * β / (1 - ρ)) * M ^ 2 / (2 * (1 - (2 * β / (1 - ρ)) * L ^ 2))) := by
  have hred :=
    weight_moment_bound_reduction (n := n) (ρ := ρ) (β := β) hρ hβ v L hL hv_lip_euc M
      h_median_le h_median_ge hlam
  -- Bound the 1D exp-square moment using the Euclidean Lipschitz bound.
  set lam : ℝ := 2 * β / (1 - ρ) with hlam_def
  have hlam0 : 0 ≤ lam := by
    have hnum : 0 ≤ 2 * β := by nlinarith
    have hden : 0 < 1 - ρ := sub_pos.2 hρ.2
    exact div_nonneg hnum hden.le
  let e : (Fin n → ℝ) ≃ᵐ GaussianSpaceEuc n := euclideanToCoord n
  let μe : Measure (GaussianSpaceEuc n) := gaussianMeasureEuc n
  let vE : GaussianSpaceEuc n → ℝ := fun x => v x.ofLp
  have hvE_meas : Measurable vE := hv_lip_euc.continuous.measurable
  have hmed_le_e : (1 / 2 : ENNReal) ≤ μe {x | vE x ≤ M} := by
    have hμe : μe = (γn n).map e := gaussianMeasureEuc_eq_map n
    have hA_meas : MeasurableSet {x : GaussianSpaceEuc n | vE x ≤ M} := by
      simpa [Set.preimage, Set.mem_Iic, vE] using (hvE_meas measurableSet_Iic)
    have hpre :
        e ⁻¹' {x : GaussianSpaceEuc n | vE x ≤ M} = {y : Fin n → ℝ | v y ≤ M} := by
      ext y
      simp [vE, e, euclideanToCoord]
    simpa [hμe, Measure.map_apply e.measurable hA_meas, hpre] using h_median_le
  have hmed_ge_e : (1 / 2 : ENNReal) ≤ μe {x | vE x ≥ M} := by
    have hμe : μe = (γn n).map e := gaussianMeasureEuc_eq_map n
    have hA_meas : MeasurableSet {x : GaussianSpaceEuc n | vE x ≥ M} := by
      simpa [Set.preimage, Set.mem_Ici, vE] using (hvE_meas measurableSet_Ici)
    have hpre :
        e ⁻¹' {x : GaussianSpaceEuc n | vE x ≥ M} = {y : Fin n → ℝ | v y ≥ M} := by
      ext y
      simp [vE, e, euclideanToCoord]
    simpa [hμe, Measure.map_apply e.measurable hA_meas, hpre] using h_median_ge
  have hbound_e :=
    DerivativeLowerBound.LipschitzExpSqEuc.lipschitz_exp_sq_moment_bound_gaussianMeasureEuc
      (n := n) (v := vE) (L := L) hL hvE_meas hv_lip_euc (M := M) hmed_le_e hmed_ge_e lam
      hlam0 (by simpa [lam, hlam_def] using hlam)
  have hint :
      (∫ x, Real.exp (lam * (v x) ^ 2 / 2) ∂(γn n)) =
        ∫ x, Real.exp (lam * (vE x) ^ 2 / 2) ∂μe := by
    have hμe : μe = (γn n).map e := gaussianMeasureEuc_eq_map n
    have hmap :
        (∫ x, Real.exp (lam * (vE x) ^ 2 / 2) ∂((γn n).map e)) =
          ∫ y, Real.exp (lam * (v y) ^ 2 / 2) ∂(γn n) := by
      have :=
        (MeasureTheory.integral_map_equiv e (f := fun x : GaussianSpaceEuc n =>
          Real.exp (lam * (vE x) ^ 2 / 2)) (μ := (γn n)))
      simpa [vE, e, euclideanToCoord] using this
    simpa [hμe] using hmap.symm
  have hbound :
      (∫ x, Real.exp (lam * (v x) ^ 2 / 2) ∂(γn n)) ≤
        (2 / Real.sqrt (1 - lam * L ^ 2)) *
          Real.exp (lam * M ^ 2 / (2 * (1 - lam * L ^ 2))) := by
    -- Transport the Euclidean bound back to coordinates.
    simpa [hint, μe] using hbound_e
  simpa [lam, hlam_def] using hred.trans hbound

end

end

end Gaussian.RobustBorell
