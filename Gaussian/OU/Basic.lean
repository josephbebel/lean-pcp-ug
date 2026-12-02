import Gaussian.NoiseOp.Basic
import Gaussian.Measure.L1Distance
import Gaussian.NoiseOp.L1Contraction
import Gaussian.NoiseOp.StronglyMeasurable

/-!
# The Ornstein–Uhlenbeck semigroup `ornsteinUhlenbeck'`

Defines `P_t f = U_{e^{-t}} f` through the Gaussian noise operator and proves its elementary
properties: measurability, the `L¹` contraction `‖P_t f - P_t g‖₁ ≤ ‖f - g‖₁` for `t ≥ 0`, and
preservation of the bounds `0 ≤ f`, `0 < f`, `f ≤ 1`, `f < 1` and `ε ≤ f ≤ 1 - ε`.
-/

namespace Gaussian
/-- The Ornstein–Uhlenbeck semigroup at time `t`, defined as the Gaussian noise operator with
`ρ = e^{-t}`:

(P_t f)(x) = E_Z[f(e^{-t}x + √(1-e^{-2t})Z)] where Z ~ N(0,1)ⁿ.

(For `t < 0` the square root is clipped to `0`.) This is the Gaussian analog of the
Bonami–Beckner operator. -/
noncomputable def ornsteinUhlenbeck' (n : ℕ) (t : ℝ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  let ρ := Real.exp (-t)
  gaussianNoiseOp n ρ f x

/-- `P_t f` is measurable when `f` is. -/
lemma measurable_ornsteinUhlenbeck'_core {n : ℕ} (t : ℝ) (f : (Fin n → ℝ) → ℝ)
    (hf : Measurable f) :
    Measurable (ornsteinUhlenbeck' n t f) := by
  unfold ornsteinUhlenbeck'
  simpa using (stronglyMeasurable_gaussianNoiseOp n (Real.exp (-t)) f hf).measurable

/-! ### `L¹` contraction -/

/-- For `t ≥ 0`, `P_t` is a contraction in the Gaussian `L¹` distance on measurable bounded
functions: `‖P_t f - P_t g‖₁ ≤ ‖f - g‖₁`. -/
lemma gaussianL1Distance'_ornsteinUhlenbeck'_le {n : ℕ}
    (t : ℝ) (ht : 0 ≤ t)
    (f g : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_bdd : ∃ M, ∀ x, |f x| ≤ M)
    (hg_bdd : ∃ M, ∀ x, |g x| ≤ M) :
    gaussianL1Distance' n (ornsteinUhlenbeck' n t f) (ornsteinUhlenbeck' n t g) ≤
      gaussianL1Distance' n f g := by
  -- Reduce to the noise operator contraction with `ρ = exp(-t)`.
  have hρ_sq : (Real.exp (-t)) ^ 2 ≤ 1 := by
    -- `exp(-t)^2 = exp(-2t) ≤ 1` since `-2t ≤ 0`.
    have harg : (-2 * t) ≤ 0 := by nlinarith [ht]
    have h : Real.exp (-2 * t) ≤ 1 := (Real.exp_le_one_iff).2 harg
    simpa [pow_two, Real.exp_add, add_assoc, two_mul, mul_assoc] using h
  have h_contract :=
    gaussianNoiseOp_contraction_L1 n (Real.exp (-t)) f g hρ_sq hf_meas hg_meas hf_bdd hg_bdd
  simpa [gaussianL1Distance', _root_.gaussianMean, ornsteinUhlenbeck', gaussianNoiseOp] using h_contract

/-! ### Bounds for ornsteinUhlenbeck'

The Ornstein-Uhlenbeck semigroup preserves bounds: if f is bounded in [0,1] or (0,1),
then so is P_t f, since P_t f is an average of f-values against a probability measure. -/

/-- `P_t f ≥ 0` when `f ≥ 0`. -/
lemma ornsteinUhlenbeck'_nonneg {n : ℕ} {t : ℝ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ∀ y, 0 ≤ f y) : 0 ≤ ornsteinUhlenbeck' n t f x := by
  unfold ornsteinUhlenbeck' gaussianNoiseOp
  apply MeasureTheory.integral_nonneg
  intro z
  exact hf _

/-- `P_t f > 0` when `f` is measurable, strictly positive and at most `1`.

An integral of a strictly positive function against the standard Gaussian product measure is
strictly positive. -/
lemma ornsteinUhlenbeck'_pos {n : ℕ} {t : ℝ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf_pos : ∀ y, 0 < f y)
    (hf_bdd : ∀ y, f y ≤ 1)
    (hf_meas : Measurable f) : 0 < ornsteinUhlenbeck' n t f x := by
  unfold ornsteinUhlenbeck' gaussianNoiseOp
  set ρ := Real.exp (-t) with hρ_def
  set σ := Real.sqrt (1 - ρ^2) with hσ_def
  set γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1) with hγn_def
  -- the integrand f(ρx + σz) is positive and at most 1
  have h_pos_integrand : ∀ z : Fin n → ℝ, 0 < f (fun i => ρ * x i + σ * z i) := fun z => hf_pos _
  have h_bdd_integrand : ∀ z : Fin n → ℝ, f (fun i => ρ * x i + σ * z i) ≤ 1 := fun z => hf_bdd _
  -- 0 < ∫ g iff the support of g has positive measure
  set g : (Fin n → ℝ) → ℝ := fun z => f (fun i => ρ * x i + σ * z i) with hg_def
  have hg_meas : Measurable g := by
    apply hf_meas.comp
    apply Measurable.of_eval (fun i => ?_)
    exact (measurable_const.add (measurable_const.mul (measurable_pi_apply i)))
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg]
  · -- The support is the whole space since f is strictly positive
    have h_support : Function.support g = Set.univ := by
      ext z
      simp only [Function.mem_support, Set.mem_univ, iff_true, hg_def]
      exact ne_of_gt (h_pos_integrand z)
    rw [h_support]
    -- γⁿ(univ) = 1 > 0 for a probability measure
    simp only [MeasureTheory.measure_univ]
    norm_num
  · intro z
    exact le_of_lt (h_pos_integrand z)
  · -- g is bounded by 1, hence integrable
    apply MeasureTheory.Integrable.of_bound (C := 1)
    · exact hg_meas.aestronglyMeasurable
    · apply Filter.Eventually.of_forall
      intro z
      rw [Real.norm_eq_abs, abs_of_pos (h_pos_integrand z)]
      exact h_bdd_integrand z

/-- `P_t f ≤ 1` when `0 ≤ f ≤ 1`. -/
lemma ornsteinUhlenbeck'_le_one {n : ℕ} {t : ℝ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf_nonneg : ∀ y, 0 ≤ f y)
    (hf_le : ∀ y, f y ≤ 1) : ornsteinUhlenbeck' n t f x ≤ 1 := by
  unfold ornsteinUhlenbeck' gaussianNoiseOp
  calc ∫ z, f (fun i => Real.exp (-t) * x i + Real.sqrt (1 - Real.exp (-t)^2) * z i)
      ∂MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    ≤ ∫ _z, (1 : ℝ) ∂MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1) := by
        apply MeasureTheory.integral_mono_of_nonneg
        · exact Filter.Eventually.of_forall (fun _ => hf_nonneg _)
        · exact MeasureTheory.integrable_const 1
        · exact Filter.Eventually.of_forall (fun z => hf_le _)
    _ = 1 := by simp [MeasureTheory.probReal_univ]

/-- `P_t f < 1` when `f` is measurable and `0 ≤ f < 1`.

Since `f(y) < 1` for all `y`, the average `∫ f dγⁿ` is `< 1`. -/
lemma ornsteinUhlenbeck'_lt_one {n : ℕ} {t : ℝ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf_lt : ∀ y, f y < 1)
    (hf_nonneg : ∀ y, 0 ≤ f y)
    (hf_meas : Measurable f) : ornsteinUhlenbeck' n t f x < 1 := by
  unfold ornsteinUhlenbeck' gaussianNoiseOp
  set ρ := Real.exp (-t) with hρ_def
  set σ := Real.sqrt (1 - ρ^2) with hσ_def
  set γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1) with hγn_def
  set g : (Fin n → ℝ) → ℝ := fun z => f (fun i => ρ * x i + σ * z i) with hg_def
  have hg_lt : ∀ z, g z < 1 := fun z => hf_lt _
  have hg_nonneg : ∀ z, 0 ≤ g z := fun z => hf_nonneg _
  have hg_meas : Measurable g := by
    apply hf_meas.comp
    apply Measurable.of_eval (fun i => ?_)
    exact (measurable_const.add (measurable_const.mul (measurable_pi_apply i)))
  have h_le : ∫ z, g z ∂γn ≤ 1 := by
    calc ∫ z, g z ∂γn ≤ ∫ _z, (1 : ℝ) ∂γn := by
           apply MeasureTheory.integral_mono_of_nonneg
           · exact Filter.Eventually.of_forall hg_nonneg
           · exact MeasureTheory.integrable_const 1
           · exact Filter.Eventually.of_forall (fun z => le_of_lt (hg_lt z))
      _ = 1 := by simp [MeasureTheory.probReal_univ]
  -- Strict inequality: `∫ (1 - g) > 0` since `1 - g > 0` everywhere, so `∫ g < ∫ 1 = 1`.
  have h_diff_pos : ∀ z, 0 < 1 - g z := fun z => sub_pos.mpr (hg_lt z)
  have h_diff_bdd : ∀ z, 1 - g z ≤ 1 := fun z => by linarith [hg_nonneg z]
  have hg_int : MeasureTheory.Integrable g γn := by
    apply MeasureTheory.Integrable.of_bound (C := 1)
    · exact hg_meas.aestronglyMeasurable
    · apply Filter.Eventually.of_forall
      intro z
      rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg z)]
      exact le_of_lt (hg_lt z)
  have h_integral_diff : ∫ z, (1 - g z) ∂γn = 1 - ∫ z, g z ∂γn := by
    rw [MeasureTheory.integral_sub (MeasureTheory.integrable_const 1) hg_int]
    simp [MeasureTheory.probReal_univ]
  have h_integral_diff_pos : 0 < ∫ z, (1 - g z) ∂γn := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg]
    · have h_support : Function.support (fun z => 1 - g z) = Set.univ := by
        ext z
        simp only [Function.mem_support, Set.mem_univ, iff_true]
        exact ne_of_gt (h_diff_pos z)
      rw [h_support]
      simp only [MeasureTheory.measure_univ]
      norm_num
    · intro z; exact le_of_lt (h_diff_pos z)
    · exact (MeasureTheory.integrable_const 1).sub hg_int
  linarith [h_integral_diff, h_integral_diff_pos]

/-- The Ornstein-Uhlenbeck semigroup preserves uniform interior bounds [ε, 1-ε].

Since P_t is a conditional expectation (averaging operator), if f ∈ [ε, 1-ε] pointwise,
then P_t f ∈ [ε, 1-ε] pointwise. Both bounds follow from positivity of P_t and `P_t 1 = 1`. -/
lemma ornsteinUhlenbeck'_uniform_interior_preserving {n : ℕ} (t : ℝ)
    (f : (Fin n → ℝ) → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hf_uni : ∀ x, ε ≤ f x ∧ f x ≤ 1 - ε)
    (hf_meas : Measurable f) (x : Fin n → ℝ) :
    ε ≤ ornsteinUhlenbeck' n t f x ∧ ornsteinUhlenbeck' n t f x ≤ 1 - ε := by
  constructor
  · -- Lower bound: P_t f ≥ ε since f ≥ ε and P_t preserves lower bounds
    unfold ornsteinUhlenbeck' gaussianNoiseOp
    set ρ := Real.exp (-t) with hρ_def
    set σ := Real.sqrt (1 - ρ^2) with hσ_def
    set γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1) with hγn_def
    set g : (Fin n → ℝ) → ℝ := fun z => f (fun i => ρ * x i + σ * z i) with hg_def
    have hg_lower : ∀ z, ε ≤ g z := fun z => (hf_uni _).1
    have hg_meas : Measurable g := by
      apply hf_meas.comp
      apply Measurable.of_eval (fun i => ?_)
      exact measurable_const.add (measurable_const.mul (measurable_pi_apply i))
    have hg_int : MeasureTheory.Integrable g γn := by
      apply MeasureTheory.Integrable.of_bound (C := 1)
      · exact hg_meas.aestronglyMeasurable
      · apply Filter.Eventually.of_forall
        intro z
        have h_bdd := (hf_uni (fun i => ρ * x i + σ * z i)).2
        have h_pos := (hf_uni (fun i => ρ * x i + σ * z i)).1
        rw [Real.norm_eq_abs, abs_of_nonneg (le_trans (le_of_lt hε) h_pos)]
        linarith
    -- ∫ g ≥ ∫ ε = ε since γn is a probability measure
    calc ε = ∫ _z, ε ∂γn := by simp [MeasureTheory.probReal_univ]
      _ ≤ ∫ z, g z ∂γn := by
          apply MeasureTheory.integral_mono (MeasureTheory.integrable_const ε) hg_int
          exact hg_lower
  · -- Upper bound: P_t f ≤ 1 - ε since f ≤ 1 - ε and P_t preserves upper bounds
    unfold ornsteinUhlenbeck' gaussianNoiseOp
    set ρ := Real.exp (-t) with hρ_def
    set σ := Real.sqrt (1 - ρ^2) with hσ_def
    set γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1) with hγn_def
    set g : (Fin n → ℝ) → ℝ := fun z => f (fun i => ρ * x i + σ * z i) with hg_def
    have hg_upper : ∀ z, g z ≤ 1 - ε := fun z => (hf_uni _).2
    have hg_nonneg : ∀ z, 0 ≤ g z := fun z => le_trans (le_of_lt hε) (hf_uni _).1
    -- ∫ g ≤ ∫ (1 - ε) = 1 - ε
    calc ∫ z, g z ∂γn ≤ ∫ _z, (1 - ε) ∂γn := by
           apply MeasureTheory.integral_mono_of_nonneg
           · exact Filter.Eventually.of_forall hg_nonneg
           · exact MeasureTheory.integrable_const (1 - ε)
           · exact Filter.Eventually.of_forall hg_upper
      _ = 1 - ε := by simp [MeasureTheory.probReal_univ]
end Gaussian
