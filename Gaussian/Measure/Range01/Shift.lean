import Gaussian.Measure.Mean

/-!
# Shifted squares and cubes of `[0,1]`-valued functions

For `a, b ∈ [0, 1]` and `ε ≥ 0`, `(a + ε)² - (b + ε)²` and `(a + ε)³ - (b + ε)³` are bounded by
`2(1 + ε)|a - b|` and `3(1 + ε)²|a - b|`. Integrated against the standard Gaussian measure, these
give Lipschitz bounds, in the `L¹` distance `∫ |g - h|`, for the Gaussian means of `(g + ε)²` and
`(g + ε)³` over measurable functions `g, h` with values in `[0, 1]`.
-/

namespace Gaussian

open _root_.MeasureTheory Gaussian

noncomputable section

lemma abs_sq_add_sub_le_two_mul_one_add
    {a b ε : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hε0 : 0 ≤ ε) :
    |(a + ε) ^ (2 : ℕ) - (b + ε) ^ (2 : ℕ)| ≤ 2 * (1 + ε) * |a - b| := by
  have haε : 0 ≤ a + ε := add_nonneg ha0 hε0
  have hbε : 0 ≤ b + ε := add_nonneg hb0 hε0
  calc
    |(a + ε) ^ (2 : ℕ) - (b + ε) ^ (2 : ℕ)|
        = |(a - b) * ((a + ε) + (b + ε))| := by
            ring_nf
    _ = |a - b| * |(a + ε) + (b + ε)| := by rw [abs_mul]
    _ = |a - b| * ((a + ε) + (b + ε)) := by
          rw [abs_of_nonneg (add_nonneg haε hbε)]
    _ ≤ |a - b| * (2 * (1 + ε)) := by
          gcongr
          linarith
    _ = 2 * (1 + ε) * |a - b| := by ring

lemma abs_cube_add_sub_le_three_mul_one_add_sq
    {a b ε : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hε0 : 0 ≤ ε) :
    |(a + ε) ^ (3 : ℕ) - (b + ε) ^ (3 : ℕ)| ≤
      3 * (1 + ε) ^ (2 : ℕ) * |a - b| := by
  have haε : 0 ≤ a + ε := add_nonneg ha0 hε0
  have hbε : 0 ≤ b + ε := add_nonneg hb0 hε0
  have haε1 : a + ε ≤ 1 + ε := by linarith
  have hbε1 : b + ε ≤ 1 + ε := by linarith
  calc
    |(a + ε) ^ (3 : ℕ) - (b + ε) ^ (3 : ℕ)|
        = |(a - b) * ((a + ε) ^ (2 : ℕ) + (a + ε) * (b + ε) + (b + ε) ^ (2 : ℕ))| := by
            ring_nf
    _ = |a - b| *
          |(a + ε) ^ (2 : ℕ) + (a + ε) * (b + ε) + (b + ε) ^ (2 : ℕ)| := by
            rw [abs_mul]
    _ = |a - b| *
          ((a + ε) ^ (2 : ℕ) + (a + ε) * (b + ε) + (b + ε) ^ (2 : ℕ)) := by
            have hpoly_nonneg :
                0 ≤ (a + ε) ^ (2 : ℕ) + (a + ε) * (b + ε) + (b + ε) ^ (2 : ℕ) := by
              nlinarith [sq_nonneg (a + ε), sq_nonneg (b + ε), haε, hbε]
            rw [abs_of_nonneg hpoly_nonneg]
    _ ≤ |a - b| * (3 * (1 + ε) ^ (2 : ℕ)) := by
          have hsq_a : (a + ε) ^ (2 : ℕ) ≤ (1 + ε) ^ (2 : ℕ) := by
            exact pow_le_pow_left₀ haε haε1 2
          have hsq_b : (b + ε) ^ (2 : ℕ) ≤ (1 + ε) ^ (2 : ℕ) := by
            exact pow_le_pow_left₀ hbε hbε1 2
          have hmul_ab : (a + ε) * (b + ε) ≤ (1 + ε) ^ (2 : ℕ) := by
            nlinarith [haε, hbε, haε1, hbε1]
          have hsum_le :
              (a + ε) ^ (2 : ℕ) + (a + ε) * (b + ε) + (b + ε) ^ (2 : ℕ) ≤
                3 * (1 + ε) ^ (2 : ℕ) := by
            nlinarith [hsq_a, hmul_ab, hsq_b]
          exact mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
    _ = 3 * (1 + ε) ^ (2 : ℕ) * |a - b| := by ring

lemma gaussianMean_nonneg_of_nonneg
    {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg : ∀ x, 0 ≤ g x) :
    0 ≤ Gaussian.gaussianMean n g := by
  unfold Gaussian.gaussianMean _root_.gaussianMean
  exact integral_nonneg hg

lemma gaussianMean_abs_sub_le
    {n : ℕ} {g h : (Fin n → ℝ) → ℝ}
    (hg_int :
      Integrable g (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))
    (hh_int :
      Integrable h (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))) :
    |Gaussian.gaussianMean n g - Gaussian.gaussianMean n h| ≤
      Gaussian.gaussianMean n (fun x => |g x - h x|) := by
  unfold Gaussian.gaussianMean _root_.gaussianMean
  rw [← MeasureTheory.integral_sub hg_int hh_int]
  exact MeasureTheory.abs_integral_le_integral_abs

lemma integrable_shift_sq_of_range01
    {n : ℕ} {g : (Fin n → ℝ) → ℝ} {ε : ℝ}
    (hg_meas : Measurable g)
    (hg_range : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hε0 : 0 ≤ ε) :
    Integrable (fun x => (g x + ε) ^ (2 : ℕ))
      (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
  refine MeasureTheory.Integrable.of_bound ?_ ((1 + ε) ^ (2 : ℕ)) ?_
  · exact ((hg_meas.add measurable_const).pow_const 2).aestronglyMeasurable
  · filter_upwards with x
    have hx := hg_range x
    have hge : 0 ≤ g x + ε := add_nonneg hx.1 hε0
    have hle : g x + ε ≤ 1 + ε := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hge _)]
    exact pow_le_pow_left₀ hge hle 2

lemma integrable_shift_cube_of_range01
    {n : ℕ} {g : (Fin n → ℝ) → ℝ} {ε : ℝ}
    (hg_meas : Measurable g)
    (hg_range : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hε0 : 0 ≤ ε) :
    Integrable (fun x => (g x + ε) ^ (3 : ℕ))
      (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
  refine MeasureTheory.Integrable.of_bound ?_ ((1 + ε) ^ (3 : ℕ)) ?_
  · exact ((hg_meas.add measurable_const).pow_const 3).aestronglyMeasurable
  · filter_upwards with x
    have hx := hg_range x
    have hge : 0 ≤ g x + ε := add_nonneg hx.1 hε0
    have hle : g x + ε ≤ 1 + ε := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hge _)]
    exact pow_le_pow_left₀ hge hle 3

/-- For measurable `g, h` with values in `[0, 1]` and `ε ≥ 0`,
`|E[(g + ε)²] - E[(h + ε)²]| ≤ 2(1 + ε) E|g - h|` under the standard Gaussian measure. -/
lemma abs_gaussianMean_shift_sq_sub_le_L1_of_range01
    {n : ℕ} {g h : (Fin n → ℝ) → ℝ} {ε : ℝ}
    (hg_meas : Measurable g) (hh_meas : Measurable h)
    (hg_range : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hh_range : ∀ x, 0 ≤ h x ∧ h x ≤ 1)
    (hε0 : 0 ≤ ε) :
    |Gaussian.gaussianMean n (fun x => (g x + ε) ^ (2 : ℕ)) -
        Gaussian.gaussianMean n (fun x => (h x + ε) ^ (2 : ℕ))| ≤
      2 * (1 + ε) *
        ∫ x, ‖g x - h x‖ ∂(Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
  have hg_int := integrable_shift_sq_of_range01 hg_meas hg_range hε0
  have hh_int := integrable_shift_sq_of_range01 hh_meas hh_range hε0
  have hbound_int :
      Integrable (fun x => 2 * (1 + ε) * ‖g x - h x‖)
        (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
    refine MeasureTheory.Integrable.of_bound
      ((hg_meas.sub hh_meas).norm.const_mul _).aestronglyMeasurable (2 * (1 + ε)) ?_
    filter_upwards with x
    have hnorm_le : ‖g x - h x‖ ≤ 1 := by
      have hgx := hg_range x
      have hhx := hh_range x
      rw [Real.norm_eq_abs]
      refine abs_le.2 ?_
      constructor <;> linarith
    have hconst_nonneg : 0 ≤ 2 * (1 + ε) := by
      nlinarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hconst_nonneg]
    simpa using mul_le_mul_of_nonneg_left hnorm_le hconst_nonneg
  calc
    |Gaussian.gaussianMean n (fun x => (g x + ε) ^ (2 : ℕ)) -
        Gaussian.gaussianMean n (fun x => (h x + ε) ^ (2 : ℕ))|
        ≤ Gaussian.gaussianMean n (fun x => |(g x + ε) ^ (2 : ℕ) - (h x + ε) ^ (2 : ℕ)|) := by
            exact gaussianMean_abs_sub_le hg_int hh_int
    _ ≤ Gaussian.gaussianMean n (fun x => 2 * (1 + ε) * ‖g x - h x‖) := by
          exact MeasureTheory.integral_mono_ae ((hg_int.sub hh_int).norm) hbound_int <|
            Filter.Eventually.of_forall (fun x => by
              simpa [Real.norm_eq_abs] using
                abs_sq_add_sub_le_two_mul_one_add
                  (a := g x) (b := h x) (ε := ε)
                  (hg_range x).1 (hg_range x).2 (hh_range x).1 (hh_range x).2 hε0)
    _ = 2 * (1 + ε) *
          ∫ x, ‖g x - h x‖ ∂(Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
          unfold Gaussian.gaussianMean _root_.gaussianMean
          rw [MeasureTheory.integral_const_mul]

/-- For measurable `g, h` with values in `[0, 1]` and `ε ≥ 0`,
`|E[(g + ε)³] - E[(h + ε)³]| ≤ 3(1 + ε)² E|g - h|` under the standard Gaussian measure. -/
lemma abs_gaussianMean_shift_cube_sub_le_L1_of_range01
    {n : ℕ} {g h : (Fin n → ℝ) → ℝ} {ε : ℝ}
    (hg_meas : Measurable g) (hh_meas : Measurable h)
    (hg_range : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hh_range : ∀ x, 0 ≤ h x ∧ h x ≤ 1)
    (hε0 : 0 ≤ ε) :
    |Gaussian.gaussianMean n (fun x => (g x + ε) ^ (3 : ℕ)) -
        Gaussian.gaussianMean n (fun x => (h x + ε) ^ (3 : ℕ))| ≤
      3 * (1 + ε) ^ (2 : ℕ) *
        ∫ x, ‖g x - h x‖ ∂(Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
  have hg_int := integrable_shift_cube_of_range01 hg_meas hg_range hε0
  have hh_int := integrable_shift_cube_of_range01 hh_meas hh_range hε0
  have hbound_int :
      Integrable (fun x => 3 * (1 + ε) ^ (2 : ℕ) * ‖g x - h x‖)
        (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
    refine MeasureTheory.Integrable.of_bound
      ((hg_meas.sub hh_meas).norm.const_mul _).aestronglyMeasurable
      (3 * (1 + ε) ^ (2 : ℕ)) ?_
    filter_upwards with x
    have hnorm_le : ‖g x - h x‖ ≤ 1 := by
      have hgx := hg_range x
      have hhx := hh_range x
      rw [Real.norm_eq_abs]
      refine abs_le.2 ?_
      constructor <;> linarith
    have hconst_nonneg : 0 ≤ 3 * (1 + ε) ^ (2 : ℕ) := by
      positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hconst_nonneg]
    simpa using mul_le_mul_of_nonneg_left hnorm_le hconst_nonneg
  calc
    |Gaussian.gaussianMean n (fun x => (g x + ε) ^ (3 : ℕ)) -
        Gaussian.gaussianMean n (fun x => (h x + ε) ^ (3 : ℕ))|
        ≤ Gaussian.gaussianMean n (fun x => |(g x + ε) ^ (3 : ℕ) - (h x + ε) ^ (3 : ℕ)|) := by
            exact gaussianMean_abs_sub_le hg_int hh_int
    _ ≤ Gaussian.gaussianMean n (fun x => 3 * (1 + ε) ^ (2 : ℕ) * ‖g x - h x‖) := by
          exact MeasureTheory.integral_mono_ae ((hg_int.sub hh_int).norm) hbound_int <|
            Filter.Eventually.of_forall (fun x => by
              simpa [Real.norm_eq_abs] using
                abs_cube_add_sub_le_three_mul_one_add_sq
                  (a := g x) (b := h x) (ε := ε)
                  (hg_range x).1 (hg_range x).2 (hh_range x).1 (hh_range x).2 hε0)
    _ = 3 * (1 + ε) ^ (2 : ℕ) *
          ∫ x, ‖g x - h x‖ ∂(Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
          unfold Gaussian.gaussianMean _root_.gaussianMean
          rw [MeasureTheory.integral_const_mul]

end

end Gaussian
