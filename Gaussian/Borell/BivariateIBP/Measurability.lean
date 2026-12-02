import Gaussian.OU.PolynomialGrowth.BorellJMeasurability
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical

/-!
# Continuity and measurability for the Borell integrands

Continuity of `P_t g` for continuous `g` of polynomial growth
(`ornsteinUhlenbeck'_continuous_poly`), continuity and measurability of the conditional-CDF
integrands `Φ((w_t - ρ v_t)/σ)` and `Φ((v_t - ρ w_t)/σ)` (with `v_t = v_t t f` and
`w_t = v_t t g`), `C²` regularity of partial derivatives, and continuity of the Hessian of `P_t f`.
-/


/-- For `a, b ≥ 0` and `m ≥ 0`: `(a + b)^m ≤ 2^m * (a^m + b^m)` (real powers).
The case `m ≤ 1` uses subadditivity of `u ↦ u^m`; the case `m > 1` uses `a + b ≤ 2 max(a, b)`. -/
lemma rpow_add_le_two_pow_mul {a b m : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 ≤ m) :
    (a + b) ^ m ≤ 2 ^ m * (a ^ m + b ^ m) := by
  rcases le_or_gt m 1 with hm1 | hm1
  · -- Concave case: m ≤ 1, so (a + b)^m ≤ a^m + b^m ≤ 2^m * (a^m + b^m)
    have h1 : (a + b) ^ m ≤ a ^ m + b ^ m := Real.rpow_add_le_add_rpow ha hb hm hm1
    have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := by
      exact Real.one_le_rpow (by linarith : (1:ℝ) ≤ 2) hm
    have hp : 0 ≤ a ^ m + b ^ m :=
      add_nonneg (Real.rpow_nonneg ha m) (Real.rpow_nonneg hb m)
    have h2 : a ^ m + b ^ m ≤ 2 ^ m * (a ^ m + b ^ m) := by
      have h2m_pos : 0 ≤ (2:ℝ) ^ m := Real.rpow_nonneg (by linarith) m
      nlinarith
    linarith
  · -- Case m > 1: (a + b)^m ≤ (2 max(a, b))^m = 2^m max(a, b)^m ≤ 2^m (a^m + b^m)
    have hm1' : 1 ≤ m := le_of_lt hm1
    have hmax : a + b ≤ 2 * max a b := by
      have := le_max_left a b
      have := le_max_right a b
      linarith
    have hmax_nn : 0 ≤ max a b := le_max_of_le_left ha
    have h1 : (a + b) ^ m ≤ (2 : ℝ) ^ m * (max a b) ^ m := by
      calc (a + b) ^ m ≤ (2 * max a b) ^ m := by
              apply Real.rpow_le_rpow (add_nonneg ha hb) hmax hm
        _ = 2 ^ m * (max a b) ^ m := by
              rw [Real.mul_rpow (by linarith : (0:ℝ) ≤ 2) hmax_nn]
    have h2 : (max a b) ^ m ≤ a ^ m + b ^ m := by
      rcases le_or_gt a b with hle | hgt
      · -- `a ≤ b`, so `max a b = b`
        have heq : max a b = b := max_eq_right hle
        rw [heq]
        have := Real.rpow_nonneg ha m
        linarith
      · -- `b < a`, so `max a b = a`
        have heq : max a b = a := max_eq_left (le_of_lt hgt)
        rw [heq]
        have := Real.rpow_nonneg hb m
        linarith
    have hp : 0 ≤ a ^ m + b ^ m := add_nonneg (Real.rpow_nonneg ha m) (Real.rpow_nonneg hb m)
    have h2m_pos : 0 ≤ (2:ℝ) ^ m := Real.rpow_nonneg (by linarith) m
    calc (a + b) ^ m ≤ (2 : ℝ) ^ m * (max a b) ^ m := h1
      _ ≤ (2 : ℝ) ^ m * (a ^ m + b ^ m) := by nlinarith

/-- `P_t g` is continuous for every continuous `g` of polynomial growth
(`ornsteinUhlenbeck'_continuous` is the bounded case).

Proof by dominated convergence: on the ball of radius 1 around `x₀`, the integrand
`g(ρx + σz)` is bounded by `C' (1 + ‖z‖^m)`, which is Gaussian-integrable. -/
lemma ornsteinUhlenbeck'_continuous_poly {n : ℕ} (t : ℝ)
    (g : (Fin n → ℝ) → ℝ) (hg_cont : Continuous g)
    (hg_bound : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖g y‖ ≤ C * (1 + ‖y‖^m)) :
    Continuous (fun x : Fin n → ℝ => ornsteinUhlenbeck' n t g x) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  unfold ornsteinUhlenbeck' gaussianNoiseOp
  let ρ := Real.exp (-t)
  let σ := Real.sqrt (1 - ρ^2)
  let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  let F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun x z => g (fun i => ρ * x i + σ * z i)
  obtain ⟨C, m, hC_pos, hm_nn, hg_poly⟩ := hg_bound
  -- Dominating function: for `x` in the ball of radius 1 around `x₀`, `‖x‖ ≤ M := ‖x₀‖ + 1`,
  -- so `‖g(ρx + σz)‖ ≤ C (1 + (|ρ| M + |σ| ‖z‖)^m) ≤ C' (1 + ‖z‖^m)`.
  let M := ‖x₀‖ + 1
  let absρ := |ρ|
  let absσ := |σ|
  let C' := C * (1 + 2^m * ((absρ * M)^m + absσ^m + 1))
  have hC'_pos : 0 < C' := by
    apply mul_pos hC_pos
    have h1 : 0 ≤ (2:ℝ)^m := Real.rpow_nonneg (by linarith : (0:ℝ) ≤ 2) m
    have h2 : 0 ≤ (absρ * M)^m := Real.rpow_nonneg (by positivity) m
    have h3 : 0 ≤ absσ^m := Real.rpow_nonneg (abs_nonneg σ) m
    have h4 : 0 ≤ 2^m * ((absρ * M)^m + absσ^m + 1) := by nlinarith
    linarith
  let bound : (Fin n → ℝ) → ℝ := fun z => C' * (1 + ‖z‖^m)
  apply MeasureTheory.continuousAt_of_dominated (bound := bound)
  · -- Measurability of each integrand
    apply Filter.Eventually.of_forall
    intro x
    apply Continuous.aestronglyMeasurable
    exact hg_cont.comp (continuous_pi fun i =>
      continuous_const.add (continuous_const.mul (continuous_apply i)))
  · -- Domination near `x₀`
    have h_ball : Metric.ball x₀ 1 ∈ nhds x₀ := Metric.ball_mem_nhds x₀ one_pos
    apply Filter.eventually_of_mem h_ball
    intro x hx
    apply MeasureTheory.ae_of_all
    intro z
    have hx_bound : ‖x‖ ≤ M := by
      have hdist : dist x x₀ < 1 := Metric.mem_ball.mp hx
      have h1 : ‖x - x₀‖ < 1 := by rwa [dist_eq_norm] at hdist
      have h2 : ‖x‖ - ‖x₀‖ ≤ ‖x - x₀‖ := norm_sub_norm_le x x₀
      linarith
    -- ‖ρx + σz‖ ≤ |ρ|‖x‖ + |σ|‖z‖ ≤ |ρ|M + |σ|‖z‖
    have h_lin_bound : ‖(fun i => ρ * x i + σ * z i)‖ ≤ absρ * M + absσ * ‖z‖ := by
      have h1 : (fun i => ρ * x i + σ * z i) = (fun i => ρ * x i) + (fun i => σ * z i) := by
        ext i; simp only [Pi.add_apply]
      have h2 : (fun i : Fin n => ρ * x i) = ρ • x := by ext i; simp [smul_eq_mul]
      have h3 : (fun i : Fin n => σ * z i) = σ • z := by ext i; simp [smul_eq_mul]
      calc ‖(fun i => ρ * x i + σ * z i)‖
          = ‖(fun i => ρ * x i) + (fun i => σ * z i)‖ := by rw [h1]
        _ ≤ ‖(fun i => ρ * x i)‖ + ‖(fun i => σ * z i)‖ := norm_add_le _ _
        _ = ‖ρ • x‖ + ‖σ • z‖ := by rw [h2, h3]
        _ = |ρ| * ‖x‖ + |σ| * ‖z‖ := by simp [norm_smul]
        _ ≤ absρ * M + absσ * ‖z‖ := by
            apply add_le_add _ le_rfl
            exact mul_le_mul_of_nonneg_left hx_bound (abs_nonneg ρ)
    have hg_at_point := hg_poly (fun i => ρ * x i + σ * z i)
    calc ‖F x z‖ = ‖g (fun i => ρ * x i + σ * z i)‖ := rfl
      _ ≤ C * (1 + ‖(fun i => ρ * x i + σ * z i)‖^m) := hg_at_point
      _ ≤ C * (1 + (absρ * M + absσ * ‖z‖)^m) := by
          gcongr
      _ ≤ C' * (1 + ‖z‖^m) := by
          -- `(a + b)^m ≤ 2^m (a^m + b^m)` by `rpow_add_le_two_pow_mul`
          have hM_pos : 0 ≤ M := by simp only [M]; linarith [norm_nonneg x₀]
          have ha : 0 ≤ absρ * M := mul_nonneg (abs_nonneg ρ) hM_pos
          have hb : 0 ≤ absσ * ‖z‖ := mul_nonneg (abs_nonneg σ) (norm_nonneg z)
          have h_rpow_bound : (absρ * M + absσ * ‖z‖)^m ≤ 2^m * ((absρ * M)^m + (absσ * ‖z‖)^m) :=
            rpow_add_le_two_pow_mul ha hb hm_nn
          -- (absσ * ‖z‖)^m = absσ^m * ‖z‖^m
          have h_prod_rpow : (absσ * ‖z‖)^m = absσ^m * ‖z‖^m := by
            rw [Real.mul_rpow (abs_nonneg σ) (norm_nonneg z)]
          rw [h_prod_rpow] at h_rpow_bound
          have h2m_nn : 0 ≤ (2:ℝ)^m := Real.rpow_nonneg (by linarith) m
          have hA_nn : 0 ≤ (absρ * M)^m := Real.rpow_nonneg ha m
          have hB_nn : 0 ≤ absσ^m := Real.rpow_nonneg (abs_nonneg σ) m
          have hZ_nn : 0 ≤ ‖z‖^m := Real.rpow_nonneg (norm_nonneg z) m
          have h_upper1 : C * (1 + (absρ * M + absσ * ‖z‖)^m) ≤
              C * (1 + 2^m * ((absρ * M)^m + absσ^m * ‖z‖^m)) := by
            apply mul_le_mul_of_nonneg_left _ (le_of_lt hC_pos)
            linarith [mul_nonneg h2m_nn (add_nonneg hA_nn (mul_nonneg hB_nn hZ_nn))]
          -- With A = (|ρ|M)^m, B = |σ|^m, Z = ‖z‖^m:
          -- 1 + 2^m (A + B Z) ≤ (1 + 2^m (A + B + 1)) (1 + Z), all terms being nonnegative.
          have h_key : 1 + 2^m * ((absρ * M)^m + absσ^m * ‖z‖^m) ≤
              (1 + 2^m * ((absρ * M)^m + absσ^m + 1)) * (1 + ‖z‖^m) := by
            have hAB1_nn : 0 ≤ (absρ * M)^m + absσ^m + 1 := by linarith
            ring_nf
            nlinarith [hA_nn, hB_nn, hZ_nn, h2m_nn, mul_nonneg h2m_nn hA_nn,
                       mul_nonneg h2m_nn hB_nn, mul_nonneg h2m_nn hZ_nn,
                       mul_nonneg h2m_nn (mul_nonneg hA_nn hZ_nn),
                       mul_nonneg h2m_nn (mul_nonneg hB_nn hZ_nn),
                       mul_nonneg hB_nn hZ_nn]
          calc C * (1 + (absρ * M + absσ * ‖z‖)^m)
              ≤ C * (1 + 2^m * ((absρ * M)^m + absσ^m * ‖z‖^m)) := h_upper1
            _ ≤ C * ((1 + 2^m * ((absρ * M)^m + absσ^m + 1)) * (1 + ‖z‖^m)) := by
                apply mul_le_mul_of_nonneg_left h_key (le_of_lt hC_pos)
            _ = C' * (1 + ‖z‖^m) := by ring
  · -- Integrability of the dominating function
    exact polynomial_times_gaussian_integrable C' m hm_nn
  · -- Continuity of each integrand in `x`
    apply MeasureTheory.ae_of_all
    intro z
    have h_inner_cont : Continuous (fun x : Fin n → ℝ => (fun i => ρ * x i + σ * z i)) :=
      continuous_pi fun i => (continuous_const.mul (continuous_apply i)).add continuous_const
    exact (hg_cont.comp h_inner_cont).continuousAt

/-- `stdNormalQuantile` is continuous on the open interval `(0, 1)`. -/
lemma stdNormalQuantile_continuousOn : ContinuousOn stdNormalQuantile (Set.Ioo 0 1) := by
  apply continuousOn_of_forall_continuousAt
  intro x ⟨hx0, hx1⟩
  exact stdNormalQuantile_continuousAt hx0 hx1

/-- For continuous `f, g` with values in `(0, 1)`, the conditional-CDF argument
`(v_t g(y) - ρ v_t f(x))/√(1 - ρ²)` is continuous in the pair `(x, y)`. The values of `P_t f`
and `P_t g` lie in `(0, 1)`, where `stdNormalQuantile` is continuous. -/
lemma continuous_cdf_arg {n : ℕ} (t ρ : ℝ)
    (f g : (Fin n → ℝ) → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hf_interior : ∀ x, 0 < f x ∧ f x < 1)
    (hg_interior : ∀ x, 0 < g x ∧ g x < 1)
    (hf_cont : Continuous f)
    (hg_cont : Continuous g) :
    Continuous (fun xy : Fin n → ℝ × ℝ =>
      (v_t t g (fun i => (xy i).2) - ρ * v_t t f (fun i => (xy i).1)) / Real.sqrt (1 - ρ^2)) := by
  refine Continuous.div_const
    (f := fun xy : Fin n → ℝ × ℝ =>
      v_t t g (fun i => (xy i).2) - ρ * v_t t f (fun i => (xy i).1)) ?_ _
  refine Continuous.sub (f := fun xy : Fin n → ℝ × ℝ => v_t t g (fun i => (xy i).2))
    (g := fun xy : Fin n → ℝ × ℝ => ρ * v_t t f (fun i => (xy i).1)) ?_ ?_
  · -- `v_t g` at the second coordinates; `P_t g` takes values in `(0, 1)`
    unfold v_t v_t'
    have hf_meas : Measurable f := hf_cont.measurable
    have hg_meas : Measurable g := hg_cont.measurable
    have hg_bound : ∀ x, ‖g x‖ ≤ 1 := fun x => by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(hg x).1, (hg x).2]
    apply ContinuousOn.comp_continuous stdNormalQuantile_continuousOn
    · exact (ornsteinUhlenbeck'_continuous t g hg_cont hg_bound).comp
        (continuous_pi fun j => (continuous_apply j).snd)
    · intro xy
      constructor
      · exact ornsteinUhlenbeck'_pos (fun y => (hg_interior y).1) (fun y => (hg y).2) hg_meas
      · exact ornsteinUhlenbeck'_lt_one (fun y => (hg_interior y).2) (fun y => (hg y).1) hg_meas
  · -- `ρ · v_t f` at the first coordinates
    unfold v_t v_t'
    have hf_meas : Measurable f := hf_cont.measurable
    have hf_bound : ∀ x, ‖f x‖ ≤ 1 := fun x => by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(hf x).1, (hf x).2]
    have h_vt_cont : Continuous (fun xy : Fin n → ℝ × ℝ =>
        stdNormalQuantile (ornsteinUhlenbeck' n t f (fun i => (xy i).1))) := by
      apply ContinuousOn.comp_continuous stdNormalQuantile_continuousOn
      · exact (ornsteinUhlenbeck'_continuous t f hf_cont hf_bound).comp
          (continuous_pi fun j => (continuous_apply j).fst)
      · intro xy
        constructor
        · exact ornsteinUhlenbeck'_pos (fun y => (hf_interior y).1) (fun y => (hf y).2) hf_meas
        · exact ornsteinUhlenbeck'_lt_one (fun y => (hf_interior y).2) (fun y => (hf y).1) hf_meas
    exact continuous_const.mul h_vt_cont

/-- `Φ((v_t g(y) - ρ v_t f(x))/√(1 - ρ²))` is continuous in `(x, y)`, for continuous `f, g` with
values in `(0, 1)`. -/
lemma continuous_Phi_val {n : ℕ} (t ρ : ℝ)
    (f g : (Fin n → ℝ) → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hf_interior : ∀ x, 0 < f x ∧ f x < 1)
    (hg_interior : ∀ x, 0 < g x ∧ g x < 1)
    (hf_cont : Continuous f)
    (hg_cont : Continuous g) :
    Continuous (fun xy : Fin n → ℝ × ℝ =>
      stdNormalCDF ((v_t t g (fun i => (xy i).2) - ρ * v_t t f (fun i => (xy i).1)) /
        Real.sqrt (1 - ρ^2))) := by
  apply stdNormalCDF_continuous.comp
  exact continuous_cdf_arg t ρ f g hf hg hf_interior hg_interior hf_cont hg_cont

/-- `Φ((v_t f(x) - ρ v_t g(y))/√(1 - ρ²))` is continuous in `(x, y)`, the counterpart of
`continuous_Phi_val` with `f` and `g` exchanged. -/
lemma continuous_Phi_val' {n : ℕ} (t ρ : ℝ)
    (f g : (Fin n → ℝ) → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hf_interior : ∀ x, 0 < f x ∧ f x < 1)
    (hg_interior : ∀ x, 0 < g x ∧ g x < 1)
    (hf_cont : Continuous f)
    (hg_cont : Continuous g) :
    Continuous (fun xy : Fin n → ℝ × ℝ =>
      stdNormalCDF ((v_t t f (fun i => (xy i).1) - ρ * v_t t g (fun i => (xy i).2)) /
        Real.sqrt (1 - ρ^2))) := by
  apply stdNormalCDF_continuous.comp
  refine Continuous.div_const
    (f := fun xy : Fin n → ℝ × ℝ =>
      v_t t f (fun i => (xy i).1) - ρ * v_t t g (fun i => (xy i).2)) ?_ _
  refine Continuous.sub (f := fun xy : Fin n → ℝ × ℝ => v_t t f (fun i => (xy i).1))
    (g := fun xy : Fin n → ℝ × ℝ => ρ * v_t t g (fun i => (xy i).2)) ?_ ?_
  · -- `v_t f` at the first coordinates
    unfold v_t v_t'
    have hf_meas : Measurable f := hf_cont.measurable
    have hf_bound : ∀ x, ‖f x‖ ≤ 1 := fun x => by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(hf x).1, (hf x).2]
    apply ContinuousOn.comp_continuous stdNormalQuantile_continuousOn
    · exact (ornsteinUhlenbeck'_continuous t f hf_cont hf_bound).comp
        (continuous_pi fun j => (continuous_apply j).fst)
    · intro xy
      constructor
      · exact ornsteinUhlenbeck'_pos (fun y => (hf_interior y).1) (fun y => (hf y).2) hf_meas
      · exact ornsteinUhlenbeck'_lt_one (fun y => (hf_interior y).2) (fun y => (hf y).1) hf_meas
  · -- `ρ · v_t g` at the second coordinates
    unfold v_t v_t'
    have hg_meas : Measurable g := hg_cont.measurable
    have hg_bound : ∀ x, ‖g x‖ ≤ 1 := fun x => by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(hg x).1, (hg x).2]
    have h_vt_cont : Continuous (fun xy : Fin n → ℝ × ℝ =>
        stdNormalQuantile (ornsteinUhlenbeck' n t g (fun i => (xy i).2))) := by
      apply ContinuousOn.comp_continuous stdNormalQuantile_continuousOn
      · exact (ornsteinUhlenbeck'_continuous t g hg_cont hg_bound).comp
          (continuous_pi fun j => (continuous_apply j).snd)
      · intro xy
        constructor
        · exact ornsteinUhlenbeck'_pos (fun y => (hg_interior y).1) (fun y => (hg y).2) hg_meas
        · exact ornsteinUhlenbeck'_lt_one (fun y => (hg_interior y).2) (fun y => (hg y).1) hg_meas
    exact continuous_const.mul h_vt_cont

/-- `Φ((v_t g(y) - ρ v_t f(x))/√(1 - ρ²))` is a.e. strongly measurable for every measure, by
`continuous_Phi_val`. -/
lemma aestronglyMeasurable_Phi_val {n : ℕ} (t ρ : ℝ)
    (f g : (Fin n → ℝ) → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hf_interior : ∀ x, 0 < f x ∧ f x < 1)
    (hg_interior : ∀ x, 0 < g x ∧ g x < 1)
    (hf_cont : Continuous f)
    (hg_cont : Continuous g)
    (μn : MeasureTheory.Measure (Fin n → ℝ × ℝ)) :
    MeasureTheory.AEStronglyMeasurable (fun xy : Fin n → ℝ × ℝ =>
      stdNormalCDF ((v_t t g (fun i => (xy i).2) - ρ * v_t t f (fun i => (xy i).1)) /
        Real.sqrt (1 - ρ^2))) μn :=
  (continuous_Phi_val t ρ f g hf hg hf_interior hg_interior hf_cont hg_cont).aestronglyMeasurable

/-- For a `C³` function `f`, each partial derivative `y ↦ ∂ᵢf(y)` is `C²`, since it is `fderiv f`
applied to a basis vector. -/
lemma contDiff_gradient_component {n : ℕ} {f : (Fin n → ℝ) → ℝ} (i : Fin n) (hf : ContDiff ℝ 3 f) :
    ContDiff ℝ 2 (fun y : Fin n → ℝ => gradient' f y i) := by
  have hf_c2 : ContDiff ℝ 2 (fderiv ℝ f) :=
    hf.fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
  have hf_diff : Differentiable ℝ f := hf.differentiable (by decide)
  have h_eq : (fun y => gradient' f y i) = (fun y => fderiv ℝ f y (Pi.single i 1)) := by
    ext y; rw [gradient_eq_fderiv i (hf_diff y)]
  rw [h_eq]
  exact hf_c2.clm_apply contDiff_const

/-- For a `C²` function `f`, each partial derivative `y ↦ ∂ᵢf(y)` is `C¹`. -/
lemma contDiff_one_gradient_component {n : ℕ} {f : (Fin n → ℝ) → ℝ} (i : Fin n) (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (fun y : Fin n → ℝ => gradient' f y i) := by
  have hf_c1 : ContDiff ℝ 1 (fderiv ℝ f) :=
    hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hf_diff : Differentiable ℝ f := hf.differentiable (by decide)
  have h_eq : (fun y => gradient' f y i) = (fun y => fderiv ℝ f y (Pi.single i 1)) := by
    ext y; rw [gradient_eq_fderiv i (hf_diff y)]
  rw [h_eq]
  exact hf_c1.clm_apply contDiff_const

/-- For `t > 0` and a `C³` function `f` with values in `[0, 1]` whose gradient and Hessian have
polynomial growth, each Hessian entry `∂ⱼ∂ᵢ(P_t f)` is continuous.

Proof: `gradient_ornsteinUhlenbeck'` and then `gradient_ornsteinUhlenbeck_poly` give
`∂ⱼ∂ᵢ(P_t f) = ρ² P_t(∂ⱼ∂ᵢf)` with `ρ = e^{-t}`, and the right-hand side is continuous by
`ornsteinUhlenbeck'_continuous_poly`. -/
lemma continuous_hessian_ornsteinUhlenbeck' {n : ℕ} (f : (Fin n → ℝ) → ℝ) (t : ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_smooth : ContDiff ℝ 3 f)
    (hf_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖gradient' (gradient' f · i) y j‖ ≤ C * (1 + ‖y‖^m))
    (ht : 0 < t)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m))
    (i j : Fin n) :
    Continuous (fun x : Fin n → ℝ =>
      gradient' (fun y => gradient' (ornsteinUhlenbeck' n t f) y i) x j) := by
  have h23 : (2 : WithTop ℕ∞) ≤ 3 := by norm_num
  have hgrad_c2 : ContDiff ℝ 2 (fun y => gradient' f y i) := contDiff_gradient_component i hf_smooth
  have hhess_f_cont : Continuous (fun x => gradient' (gradient' f · i) x j) :=
    continuous_gradient' (fun y => gradient' f y i) hgrad_c2 j
  -- `g` is the `(i, j)` Hessian entry of `f`
  let g : (Fin n → ℝ) → ℝ := fun y => gradient' (gradient' f · i) y j
  have hg_cont : Continuous g := hhess_f_cont
  obtain ⟨C, m, hC_pos, hm_nn, hg_poly⟩ := hf_hess_growth
  have hg_bound : ∃ C' m' : ℝ, 0 < C' ∧ 0 ≤ m' ∧ ∀ y, ‖g y‖ ≤ C' * (1 + ‖y‖^m') :=
    ⟨C, m, hC_pos, hm_nn, fun y => hg_poly i j y⟩
  -- `ρ² P_t g` is continuous
  have hPtg_cont : Continuous (fun x => ornsteinUhlenbeck' n t g x) :=
    ornsteinUhlenbeck'_continuous_poly t g hg_cont hg_bound
  let ρ := Real.exp (-t)
  have h_result_cont : Continuous (fun x => ρ^2 * ornsteinUhlenbeck' n t g x) :=
    continuous_const.mul hPtg_cont
  -- It remains to show `∂ⱼ∂ᵢ(P_t f) = ρ² P_t g`.

  let grad_f_i : (Fin n → ℝ) → ℝ := fun y => gradient' f y i
  have hgrad_f_i_c2 : ContDiff ℝ 2 grad_f_i := hgrad_c2

  obtain ⟨C_grad, m_grad, hC_grad_pos, hm_grad_nn, hgrad_bound⟩ := hf_grad_growth
  have hgrad_f_i_growth : ∃ C' m' : ℝ, 0 < C' ∧ 0 ≤ m' ∧ ∀ y, ‖grad_f_i y‖ ≤ C' * (1 + ‖y‖^m') :=
    ⟨C_grad, m_grad, hC_grad_pos, hm_grad_nn, fun y => hgrad_bound i y⟩

  have hgrad_grad_f_i_growth : ∃ C' m' : ℝ, 0 < C' ∧ 0 ≤ m' ∧ ∀ k y, ‖gradient' grad_f_i y k‖ ≤ C' * (1 + ‖y‖^m') :=
    ⟨C, m, hC_pos, hm_nn, fun k y => hg_poly i k y⟩

  have hf_grad_growth' : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m) :=
    ⟨C_grad, m_grad, hC_grad_pos, hm_grad_nn, hgrad_bound⟩

  -- First derivative: `∂ᵢ(P_t f) = ρ P_t(∂ᵢf)`
  have hf_c2 : ContDiff ℝ 2 f := hf_smooth.of_le h23
  have h_grad_Ptf_eq : ∀ y, gradient' (ornsteinUhlenbeck' n t f) y i =
      ρ * ornsteinUhlenbeck' n t grad_f_i y := fun y => by
    have h := gradient_ornsteinUhlenbeck' f t y hf ht hf_c2 hf_grad_growth' i
    simp only [ρ] at h ⊢
    convert h using 2
    unfold ornsteinUhlenbeck' gaussianNoiseOp
    simp only [grad_f_i]
    congr 1
    ext z
    congr 1
    funext k
    have h_exp_sq : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
      rw [sq, ← Real.exp_add]; ring_nf
    simp only [h_exp_sq]

  have h_fun_eq : (fun y => gradient' (ornsteinUhlenbeck' n t f) y i) =
      fun y => ρ * ornsteinUhlenbeck' n t grad_f_i y := funext h_grad_Ptf_eq

  have hPt_grad_f_i_diff : Differentiable ℝ (ornsteinUhlenbeck' n t grad_f_i) := fun x =>
    ornsteinUhlenbeck'_differentiable grad_f_i t x ht hgrad_f_i_c2 hgrad_f_i_growth hgrad_grad_f_i_growth

  have h_rewrite : (fun x => gradient' (fun y => gradient' (ornsteinUhlenbeck' n t f) y i) x j) =
      fun x => ρ * gradient' (ornsteinUhlenbeck' n t grad_f_i) x j := by
    ext x
    rw [h_fun_eq]
    have h_diff_at := hPt_grad_f_i_diff x
    have h_smul := gradient_const_smul' ρ h_diff_at
    rw [h_smul]
    simp only [Pi.smul_apply, smul_eq_mul]

  rw [h_rewrite]

  -- Second derivative: `∂ⱼ P_t(∂ᵢf) = ρ P_t g`, so `∂ⱼ∂ᵢ(P_t f) = ρ² P_t g`

  have h_exp_sq : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
    rw [sq, ← Real.exp_add]; ring_nf

  have h_grad2_eq : ∀ x, gradient' (ornsteinUhlenbeck' n t grad_f_i) x j =
      ρ * ornsteinUhlenbeck' n t g x := fun x => by
    have h := gradient_ornsteinUhlenbeck_poly grad_f_i t x ht hgrad_f_i_c2 hgrad_f_i_growth hgrad_grad_f_i_growth j
    simp only [ρ, g, grad_f_i] at h ⊢
    convert h using 2
    unfold ornsteinUhlenbeck' gaussianNoiseOp
    -- The two integrals agree since `√(1 - ρ²) = √(1 - e^{-2t})`
    apply MeasureTheory.integral_congr_ae
    apply MeasureTheory.ae_of_all
    intro z
    simp only [h_exp_sq]

  have h_final_eq : (fun x => ρ * gradient' (ornsteinUhlenbeck' n t grad_f_i) x j) =
      fun x => ρ^2 * ornsteinUhlenbeck' n t g x := by
    ext x; rw [h_grad2_eq x]; ring

  rw [h_final_eq]
  exact h_result_cont



end Gaussian
