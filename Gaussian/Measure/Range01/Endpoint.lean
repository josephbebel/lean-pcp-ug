import Gaussian.Measure.Range01.Shift

/-!
# Moments of shifted `[0,1]`-valued functions as the shift tends to zero

For a measurable `g : (Fin n → ℝ) → [0, 1]`, the Gaussian means of `(g + ε)²` and `(g + ε)³`
converge to those of `g²` and `g³` as `ε → 0⁺`. The proofs use the elementary bounds
`|(a + ε)² - a²| ≤ 2(1 + ε)ε` and `|(a + ε)³ - a³| ≤ 3(1 + ε)²ε` for `a ∈ [0, 1]`, `ε ≥ 0`.
-/

namespace Gaussian

open _root_.MeasureTheory Gaussian

noncomputable section

lemma abs_sq_shift_sub_sq_le
    {a ε : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hε0 : 0 ≤ ε) :
    |(a + ε) ^ (2 : ℕ) - a ^ (2 : ℕ)| ≤ 2 * (1 + ε) * ε := by
  calc
    |(a + ε) ^ (2 : ℕ) - a ^ (2 : ℕ)| = |ε * (2 * a + ε)| := by ring_nf
    _ = ε * |2 * a + ε| := by rw [abs_mul, abs_of_nonneg hε0]
    _ = ε * (2 * a + ε) := by
          rw [abs_of_nonneg]
          positivity
    _ ≤ ε * (2 * (1 + ε)) := by
          gcongr
          linarith
    _ = 2 * (1 + ε) * ε := by ring

lemma abs_cube_shift_sub_cube_le
    {a ε : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hε0 : 0 ≤ ε) :
    |(a + ε) ^ (3 : ℕ) - a ^ (3 : ℕ)| ≤ 3 * (1 + ε) ^ (2 : ℕ) * ε := by
  calc
    |(a + ε) ^ (3 : ℕ) - a ^ (3 : ℕ)| =
        |ε * ((a + ε) ^ (2 : ℕ) + (a + ε) * a + a ^ (2 : ℕ))| := by
          ring_nf
    _ = ε * |(a + ε) ^ (2 : ℕ) + (a + ε) * a + a ^ (2 : ℕ)| := by
          rw [abs_mul, abs_of_nonneg hε0]
    _ = ε * ((a + ε) ^ (2 : ℕ) + (a + ε) * a + a ^ (2 : ℕ)) := by
          rw [abs_of_nonneg]
          positivity
    _ ≤ ε * (3 * (1 + ε) ^ (2 : ℕ)) := by
          have haε1 : a + ε ≤ 1 + ε := by linarith
          have hsq1 : (a + ε) ^ (2 : ℕ) ≤ (1 + ε) ^ (2 : ℕ) := by
            exact pow_le_pow_left₀ (add_nonneg ha0 hε0) haε1 2
          have hsq2 : a ^ (2 : ℕ) ≤ (1 + ε) ^ (2 : ℕ) := by
            have : a ≤ 1 + ε := by linarith
            exact pow_le_pow_left₀ ha0 this 2
          have hmul : (a + ε) * a ≤ (1 + ε) ^ (2 : ℕ) := by
            nlinarith [ha0, ha1, hε0, haε1]
          gcongr
          nlinarith [hsq1, hmul, hsq2]
    _ = 3 * (1 + ε) ^ (2 : ℕ) * ε := by ring

lemma integrable_sq_of_range01
    {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg_meas : Measurable g)
    (hg_range : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    Integrable (fun x => g x ^ (2 : ℕ))
      (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
  simpa using integrable_shift_sq_of_range01 hg_meas hg_range (show 0 ≤ (0 : ℝ) by positivity)

lemma integrable_cube_of_range01
    {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg_meas : Measurable g)
    (hg_range : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    Integrable (fun x => g x ^ (3 : ℕ))
      (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
  simpa using integrable_shift_cube_of_range01 hg_meas hg_range (show 0 ≤ (0 : ℝ) by positivity)

/-- For measurable `g` with values in `[0, 1]`, `E[(g + ε)²] → E[g²]` under the standard Gaussian
measure as `ε → 0⁺`. -/
theorem tendsto_gaussianMean_shift_sq_at_zero_of_range01
    {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg_meas : Measurable g)
    (hg_range : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    Filter.Tendsto
      (fun ε => Gaussian.gaussianMean n (fun z => (g z + ε) ^ (2 : ℕ)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Gaussian.gaussianMean n (fun z => g z ^ (2 : ℕ)))) := by
  have hupper :
      Filter.Tendsto (fun ε : ℝ => 2 * (1 + ε) * ε)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hcont : Continuous (fun ε : ℝ => 2 * (1 + ε) * ε) := by
      continuity
    have h0 : ContinuousAt (fun ε : ℝ => 2 * (1 + ε) * ε) (0 : ℝ) := hcont.continuousAt
    simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
  have hg_int := integrable_sq_of_range01 hg_meas hg_range
  have habs :
      Filter.Tendsto
        (fun ε =>
          |Gaussian.gaussianMean n (fun z => (g z + ε) ^ (2 : ℕ)) -
            Gaussian.gaussianMean n (fun z => g z ^ (2 : ℕ))|)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds) hupper ?_ ?_
    · simp only [Filter.Eventually]
      exact Filter.Eventually.of_forall (fun ε => abs_nonneg _)
    · filter_upwards [eventually_mem_nhdsWithin] with ε hε_mem
      have hε0 : 0 ≤ ε := by
        have : ε ∈ Set.Ioi (0 : ℝ) := by simpa using hε_mem
        exact le_of_lt this
      calc
        |Gaussian.gaussianMean n (fun z => (g z + ε) ^ (2 : ℕ)) -
            Gaussian.gaussianMean n (fun z => g z ^ (2 : ℕ))|
            ≤ Gaussian.gaussianMean n (fun z => |(g z + ε) ^ (2 : ℕ) - g z ^ (2 : ℕ)|) := by
                exact gaussianMean_abs_sub_le
                  (integrable_shift_sq_of_range01 hg_meas hg_range hε0) hg_int
        _ ≤ Gaussian.gaussianMean n (fun z => 2 * (1 + ε) * ε) := by
              have habs_int :
                  Integrable (fun z => |(g z + ε) ^ (2 : ℕ) - g z ^ (2 : ℕ)|)
                    (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
                exact ((integrable_shift_sq_of_range01 hg_meas hg_range hε0).sub hg_int).norm
              have hconst_int :
                  Integrable (fun _ : Fin n → ℝ => 2 * (1 + ε) * ε)
                    (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
                exact integrable_const _
              exact MeasureTheory.integral_mono habs_int hconst_int (fun z => by
                simpa using abs_sq_shift_sub_sq_le (a := g z) (ε := ε)
                  (hg_range z).1 (hg_range z).2 hε0)
        _ = 2 * (1 + ε) * ε := by
              unfold Gaussian.gaussianMean _root_.gaussianMean
              simp
  have hsub :
      Filter.Tendsto
        (fun ε =>
          Gaussian.gaussianMean n (fun z => (g z + ε) ^ (2 : ℕ)) -
            Gaussian.gaussianMean n (fun z => g z ^ (2 : ℕ)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    exact (tendsto_zero_iff_abs_tendsto_zero _).2 habs
  simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
    hsub.const_add (Gaussian.gaussianMean n (fun z => g z ^ (2 : ℕ)))

/-- For measurable `g` with values in `[0, 1]`, `E[(g + ε)³] → E[g³]` under the standard Gaussian
measure as `ε → 0⁺`. -/
theorem tendsto_gaussianMean_shift_cube_at_zero_of_range01
    {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg_meas : Measurable g)
    (hg_range : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    Filter.Tendsto
      (fun ε => Gaussian.gaussianMean n (fun z => (g z + ε) ^ (3 : ℕ)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Gaussian.gaussianMean n (fun z => g z ^ (3 : ℕ)))) := by
  have hupper :
      Filter.Tendsto (fun ε : ℝ => 3 * (1 + ε) ^ (2 : ℕ) * ε)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hcont : Continuous (fun ε : ℝ => 3 * (1 + ε) ^ (2 : ℕ) * ε) := by
      continuity
    have h0 : ContinuousAt (fun ε : ℝ => 3 * (1 + ε) ^ (2 : ℕ) * ε) (0 : ℝ) := hcont.continuousAt
    simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
  have hg_int := integrable_cube_of_range01 hg_meas hg_range
  have habs :
      Filter.Tendsto
        (fun ε =>
          |Gaussian.gaussianMean n (fun z => (g z + ε) ^ (3 : ℕ)) -
            Gaussian.gaussianMean n (fun z => g z ^ (3 : ℕ))|)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds) hupper ?_ ?_
    · simp only [Filter.Eventually]
      exact Filter.Eventually.of_forall (fun ε => abs_nonneg _)
    · filter_upwards [eventually_mem_nhdsWithin] with ε hε_mem
      have hε0 : 0 ≤ ε := by
        have : ε ∈ Set.Ioi (0 : ℝ) := by simpa using hε_mem
        exact le_of_lt this
      calc
        |Gaussian.gaussianMean n (fun z => (g z + ε) ^ (3 : ℕ)) -
            Gaussian.gaussianMean n (fun z => g z ^ (3 : ℕ))|
            ≤ Gaussian.gaussianMean n (fun z => |(g z + ε) ^ (3 : ℕ) - g z ^ (3 : ℕ)|) := by
                exact gaussianMean_abs_sub_le
                  (integrable_shift_cube_of_range01 hg_meas hg_range hε0) hg_int
        _ ≤ Gaussian.gaussianMean n (fun z => 3 * (1 + ε) ^ (2 : ℕ) * ε) := by
              have habs_int :
                  Integrable (fun z => |(g z + ε) ^ (3 : ℕ) - g z ^ (3 : ℕ)|)
                    (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
                exact ((integrable_shift_cube_of_range01 hg_meas hg_range hε0).sub hg_int).norm
              have hconst_int :
                  Integrable (fun _ : Fin n → ℝ => 3 * (1 + ε) ^ (2 : ℕ) * ε)
                    (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
                exact integrable_const _
              exact MeasureTheory.integral_mono habs_int hconst_int (fun z => by
                simpa using abs_cube_shift_sub_cube_le (a := g z) (ε := ε)
                  (hg_range z).1 (hg_range z).2 hε0)
        _ = 3 * (1 + ε) ^ (2 : ℕ) * ε := by
              unfold Gaussian.gaussianMean _root_.gaussianMean
              simp
  have hsub :
      Filter.Tendsto
        (fun ε =>
          Gaussian.gaussianMean n (fun z => (g z + ε) ^ (3 : ℕ)) -
            Gaussian.gaussianMean n (fun z => g z ^ (3 : ℕ)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    exact (tendsto_zero_iff_abs_tendsto_zero _).2 habs
  simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
    hsub.const_add (Gaussian.gaussianMean n (fun z => g z ^ (3 : ℕ)))

end

end Gaussian
