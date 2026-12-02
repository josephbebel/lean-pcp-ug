import Gaussian.Isoperimetry.SetLevel
import Gaussian.RobustBorell.Lipschitz.ConcentrationEuc
import ForMathlib.Data.Real.MulCancelCompat
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
open Finset

namespace Gaussian.RobustBorell

open BigOperators Real _root_.MeasureTheory

open Classical

/-!
# Gaussian concentration and mean–median comparison

Analytic lemmas for the derivative lower bound of the robust Borell proof:
- Gaussian concentration from isoperimetry (median form)
- Chernoff tail bounds for `stdNormalCDF`
- the mean–median comparison used in the one-function reverse-Hölder argument
- existence of a median for a measurable function under a probability measure
-/

/-! ### Chernoff bounds for the standard normal CDF -/

/-- Chernoff bound for the standard Gaussian tail: `1 - Φ(s) ≤ exp(-s²/2)` for `s ≥ 0`. -/
lemma one_sub_stdNormalCDF_le_exp_neg_sq_div_two {s : ℝ} (hs : 0 ≤ s) :
    1 - stdNormalCDF s ≤ Real.exp (-(s ^ 2) / 2) := by
  -- Handle s = 0 case separately (1 - Φ(0) = 1/2 ≤ 1 = exp(0))
  by_cases hs0 : s = 0
  · simp only [hs0, sq, mul_zero, neg_zero, zero_div, Real.exp_zero]
    have : stdNormalCDF 0 = 1/2 := stdNormalCDF_zero
    linarith [stdNormalCDF_nonneg 0, stdNormalCDF_le_one 0]
  have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
  let μ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  have : IsProbabilityMeasure μ :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal))
  -- Markov for `exp (s*x)` at threshold `exp (s*s)`.
  have h_nonneg : (fun _ : ℝ => (0 : ℝ)) ≤ᵐ[μ] fun x => Real.exp (s * x) := by
    exact ae_of_all μ (fun _ => Real.exp_nonneg _)
  have h_int : Integrable (fun x : ℝ => Real.exp (s * x)) μ := by
    simpa [μ, mul_comm] using
      (ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal)) s)
  have h_markov :
      Real.exp (s * s) * μ.real {x : ℝ | Real.exp (s * s) ≤ Real.exp (s * x)}
        ≤ ∫ x : ℝ, Real.exp (s * x) ∂μ := by
    simpa using
      (MeasureTheory.mul_meas_ge_le_integral_of_nonneg (μ := μ) h_nonneg h_int (Real.exp (s * s)))
  -- Identify the event `{x | exp(s*s) ≤ exp(s*x)} = Ici s` for `s > 0`.
  have h_event :
      {x : ℝ | Real.exp (s * s) ≤ Real.exp (s * x)} = Set.Ici s := by
    ext x
    have hmono := Real.exp_strictMono
    constructor
    · intro h
      have hle : s * s ≤ s * x := (hmono.le_iff_le).1 h
      -- `ForMathlib.Compat.le_of_mul_le_mul_left_of_pos_real` avoids the `PosMulReflectLE`
      -- instance that `le_of_mul_le_mul_left` requires.
      exact
        ForMathlib.Compat.le_of_mul_le_mul_left_of_pos_real (a := s) (b := s) (c := x) hs_pos
          (by simpa [mul_assoc] using hle)
    · intro hx
      have : s ≤ x := Set.mem_Ici.mp hx
      have : s * s ≤ s * x := mul_le_mul_of_nonneg_left this hs_pos.le
      exact (hmono.le_iff_le).2 this
  -- Evaluate the MGF: E[exp(sX)] = exp(s^2/2) for X~N(0,1).
  have h_mgf :
      (∫ x : ℝ, Real.exp (s * x) ∂μ) = Real.exp (s ^ 2 / 2) := by
    have := congrArg (fun F => F s)
      (ProbabilityTheory.mgf_fun_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal)))
    simpa [ProbabilityTheory.mgf, μ, mul_assoc, mul_comm, mul_left_comm] using this
  -- Divide by `exp(s*s)` and simplify.
  have hs_exp_pos : 0 < Real.exp (s * s) := Real.exp_pos _
  have hIci :
      μ.real (Set.Ici s) ≤ Real.exp (-(s ^ 2) / 2) := by
    have h1 : Real.exp (s * s) * μ.real (Set.Ici s) ≤ Real.exp (s ^ 2 / 2) := by
      rw [← h_event, ← h_mgf]
      exact h_markov
    have hle : μ.real (Set.Ici s) ≤ Real.exp (s ^ 2 / 2) / Real.exp (s * s) :=
      (le_div_iff₀ hs_exp_pos).2 (by rw [mul_comm]; exact h1)
    -- exp(a)/exp(b) = exp(a-b)
    have heq : Real.exp (s ^ 2 / 2) / Real.exp (s * s) = Real.exp (-(s ^ 2) / 2) := by
      rw [div_eq_iff (Real.exp_ne_zero _), ← Real.exp_add]
      congr 1
      ring
    rw [heq] at hle
    exact hle
  -- Convert `{x | x > s}` to `Ici s` by monotonicity, and rewrite with `stdNormalCDF`.
  have hIoi_le : μ.real (Set.Ioi s) ≤ μ.real (Set.Ici s) :=
    MeasureTheory.measureReal_mono (fun x hx => le_of_lt (Set.mem_Ioi.mp hx))
  have hIoi_id : μ.real (Set.Ioi s) = 1 - stdNormalCDF s := by
    simpa [μ] using (stdNormalCDF_Ioi (t := s))
  calc
    1 - stdNormalCDF s = μ.real (Set.Ioi s) := by symm; exact hIoi_id
    _ ≤ μ.real (Set.Ici s) := hIoi_le
    _ ≤ Real.exp (-(s ^ 2) / 2) := hIci

/-- Chernoff bound for the lower Gaussian tail: `Φ(-s) ≤ exp(-s²/2)` for `s ≥ 0`. -/
lemma stdNormalCDF_neg_le_exp_neg_sq_div_two {s : ℝ} (hs : 0 ≤ s) :
    stdNormalCDF (-s) ≤ Real.exp (-(s ^ 2) / 2) := by
  -- Φ(-s) = 1 - Φ(s)
  simpa [stdNormalCDF_neg] using one_sub_stdNormalCDF_le_exp_neg_sq_div_two (s := s) hs

/-! ### Gaussian concentration (median form) -/

/-- Gaussian concentration around a median, coordinate form: if `g` is `L`-Lipschitz (in the sup
metric on `Fin n → ℝ`) and `γₙ{g ≤ 0} ≥ 1/2`, then `γₙ{g ≥ L s} ≤ 1 - Φ(s)` for every `s > 0`. -/
lemma gaussian_concentration_lipschitz_median_zero {n : ℕ}
    (g : (Fin n → ℝ) → ℝ) (L : ℝ) (hL : 0 < L)
    (hg_meas : Measurable g) (hg_lip : LipschitzWith ⟨L, hL.le⟩ g)
    (h_median :
      (1 / 2 : ENNReal) ≤
          (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))
            {x | g x ≤ 0}) (s : ℝ) (hs : 0 < s) :
    (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))
        {x | g x ≥ L * s} ≤ ENNReal.ofReal (1 - stdNormalCDF s) := by
  classical
  let μn : Measure (Fin n → ℝ) := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have : IsProbabilityMeasure μn := by
    simpa [μn] using (MeasureTheory.Measure.pi.instIsProbabilityMeasure
      (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))

  let A : Set (Fin n → ℝ) := {x | g x ≤ 0}
  have hA_meas : MeasurableSet A := by
    have : MeasurableSet (g ⁻¹' Set.Iic (0 : ℝ)) := hg_meas measurableSet_Iic
    simpa [A, Set.preimage, Set.mem_Iic] using this

  let T : Set (Fin n → ℝ) := {x | g x ≥ L * s}
  have hT_meas : MeasurableSet T := by
    have : MeasurableSet (g ⁻¹' Set.Ici (L * s)) := hg_meas measurableSet_Ici
    simpa [T, Set.preimage, Set.mem_Ici] using this

  have hTail_subset :
      T ⊆ (Metric.thickening s A)ᶜ := by
    intro x hxT hxThick
    rcases (Metric.mem_thickening_iff.mp hxThick) with ⟨z, hzA, hxz⟩
    have hz0 : g z ≤ 0 := hzA
    have hLip := hg_lip.norm_sub_le x z
    have hx_lt : g x < L * s := by
      have hxz_lt : dist x z < s := hxz
      have hdist_lt : (L : ℝ) * dist x z < L * s := by
        exact ForMathlib.Compat.mul_lt_mul_of_pos_left_real (a := L) (b := dist x z) (c := s) hL hxz_lt
      have habs : |g x - g z| < L * s :=
        lt_of_le_of_lt hLip hdist_lt
      have hsub : g x - g z < L * s := lt_of_le_of_lt (le_abs_self _) habs
      have : g x < L * s + g z := by linarith
      exact lt_of_lt_of_le (by simpa [add_comm, add_left_comm, add_assoc] using this) (by linarith)
    exact (not_lt_of_ge hxT) hx_lt

  have hTail_le_compl : μn T ≤ μn (Metric.thickening s A)ᶜ :=
    MeasureTheory.measure_mono hTail_subset

  have h_thick_toReal :
      (μn (Metric.thickening s A)).toReal ≥ stdNormalCDF s := by
    simpa [μn, A] using
      (gaussian_isoperimetric_halfspace (n := n) (A := A) (s := s) hs hA_meas
        (by simpa [μn, A] using h_median))

  have h_thick_ge : ENNReal.ofReal (stdNormalCDF s) ≤ μn (Metric.thickening s A) := by
    have hne : μn (Metric.thickening s A) ≠ ⊤ := MeasureTheory.measure_ne_top _ _
    exact (ENNReal.ofReal_le_iff_le_toReal hne).2 h_thick_toReal

  have h_compl_le :
      μn (Metric.thickening s A)ᶜ ≤ 1 - ENNReal.ofReal (stdNormalCDF s) := by
    simpa using
      (MeasureTheory.prob_compl_le_one_sub_of_le_prob (μ := μn) (s := Metric.thickening s A)
        h_thick_ge (Metric.isOpen_thickening.measurableSet))

  have h_one_sub :
      (1 : ENNReal) - ENNReal.ofReal (stdNormalCDF s) = ENNReal.ofReal (1 - stdNormalCDF s) := by
    have h0 : 0 ≤ stdNormalCDF s := stdNormalCDF_nonneg s
    calc
      (1 : ENNReal) - ENNReal.ofReal (stdNormalCDF s)
          = ENNReal.ofReal (1 : ℝ) - ENNReal.ofReal (stdNormalCDF s) := by
              simp [ENNReal.ofReal_one]
      _ = ENNReal.ofReal (1 - stdNormalCDF s) := by
            simpa [ENNReal.ofReal_one] using
              (ENNReal.ofReal_sub (p := (1 : ℝ)) (q := stdNormalCDF s) h0).symm

  have : μn T ≤ ENNReal.ofReal (1 - stdNormalCDF s) := by
    calc
      μn T ≤ μn (Metric.thickening s A)ᶜ := hTail_le_compl
      _ ≤ 1 - ENNReal.ofReal (stdNormalCDF s) := h_compl_le
      _ = ENNReal.ofReal (1 - stdNormalCDF s) := h_one_sub
  simpa [μn, T] using this

/-! ### Mean–median comparison for `Φ ∘ v`

The mean–median inequality used in the one-function reverse-Hölder argument of the robust Borell
proof.
-/

/-- Mean–median comparison for `Φ ∘ v`: if `v` is `L`-Lipschitz, `N ≤ 0` and `γₙ{v ≤ N} ≥ 1/2`,
then `E_γ[Φ(v)] ≤ 2 exp(-N² / (2(1+L)²))`. -/
lemma mean_median_bound_of_lipschitz {n : ℕ}
    (v : (Fin n → ℝ) → ℝ) (L : ℝ) (hL : 0 < L)
    (hv_meas : Measurable v) (hv_lip : LipschitzWith ⟨L, hL.le⟩ v)
    (N : ℝ)
    (hN_med : (1 / 2 : ENNReal) ≤
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))
        {x | v x ≤ N})
    (hN : N ≤ 0) :
    (∫ x, stdNormalCDF (v x) ∂(MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))
      ≤ 2 * Real.exp (-(N ^ 2) / (2 * (1 + L) ^ 2)) := by
  classical
  let μn : Measure (Fin n → ℝ) := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have : IsProbabilityMeasure μn := by
    simpa [μn] using (MeasureTheory.Measure.pi.instIsProbabilityMeasure
      (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))
  by_cases hN0 : N = 0
  · -- Trivial bound: `0 ≤ Φ(v) ≤ 1`, hence the mean is ≤ 1 ≤ 2 = RHS.
    have : IsFiniteMeasure μn := by infer_instance
    have h_int_le_one : (∫ x, stdNormalCDF (v x) ∂μn) ≤ (∫ _x, (1 : ℝ) ∂μn) := by
      refine MeasureTheory.integral_mono_of_nonneg ?_ (MeasureTheory.integrable_const 1) ?_
      · exact Filter.Eventually.of_forall (fun x => stdNormalCDF_nonneg (v x))
      · exact Filter.Eventually.of_forall (fun x => stdNormalCDF_le_one (v x))
    have h_one : (∫ _x, (1 : ℝ) ∂μn) = 1 := by
      simp only [MeasureTheory.integral_const, smul_eq_mul]
      rw [MeasureTheory.Measure.real, MeasureTheory.IsProbabilityMeasure.measure_univ, ENNReal.toReal_one]
      norm_num
    have h_mean_le_one : (∫ x, stdNormalCDF (v x) ∂μn) ≤ 1 := by simpa [h_one] using h_int_le_one
    have hR : (2 : ℝ) * Real.exp (-(N ^ 2) / (2 * (1 + L) ^ 2)) = 2 := by
      simp [hN0]
    have : (∫ x, stdNormalCDF (v x) ∂μn) ≤ 2 := le_trans h_mean_le_one (by norm_num)
    simpa [μn, hR] using this
  -- Let g = v - N so that g has median 0.
  let g : (Fin n → ℝ) → ℝ := fun x => v x - N
  have hg_meas : Measurable g := hv_meas.sub measurable_const
  have hg_lip : LipschitzWith ⟨L, hL.le⟩ g := by
    intro x y
    simpa [g] using hv_lip x y
  have h_med0 : (1 / 2 : ENNReal) ≤ μn {x | g x ≤ 0} := by
    simpa [μn, g, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hN_med
  -- For any s ≥ 0, P(v ≥ N + L*s) ≤ 1 - Φ(s).
  have h_tail : ∀ s : ℝ, 0 < s →
      μn {x | v x ≥ N + L * s} ≤ ENNReal.ofReal (1 - stdNormalCDF s) := by
    intro s hs
    -- apply concentration to `g` at level `L*s`
    have h_conc := gaussian_concentration_lipschitz_median_zero (n := n) g L hL hg_meas hg_lip h_med0 s hs
    simpa [μn, g, sub_eq_add_neg, add_assoc, add_comm, add_left_comm, mul_assoc] using h_conc
  -- Choose s₀ = (-N)/(1+L), so that N + L*s₀ = N/(1+L) and s₀ ≥ 0.
  have h1L_pos : 0 < 1 + L := by linarith
  let s0 : ℝ := (-N) / (1 + L)
  have hs0_nonneg : 0 ≤ s0 := by
    have : 0 ≤ -N := by linarith
    exact div_nonneg this h1L_pos.le
  have hNs0 : N + L * s0 = N / (1 + L) := by
    simp [s0, div_eq_mul_inv]
    field_simp [ne_of_gt h1L_pos]
    ring
  -- Bound the mean by splitting at `N/(1+L)`.
  have h_mean_le :
      (∫ x, stdNormalCDF (v x) ∂μn) ≤
        stdNormalCDF (N / (1 + L)) + (1 - stdNormalCDF s0) := by
    have h_event_meas : MeasurableSet {x | v x ≥ N / (1 + L)} :=
      hv_meas measurableSet_Ici
    have hone : Integrable (fun _ : Fin n → ℝ => (1 : ℝ)) μn := integrable_const _
    have h_ind_int : Integrable (fun x => if v x ≥ N / (1 + L) then (1 : ℝ) else 0) μn := by
      refine (hone.indicator h_event_meas).congr (Filter.Eventually.of_forall fun x => ?_)
      by_cases hx : v x ≥ N / (1 + L) <;> simp [Set.indicator, hx]
    -- Φ(v) ≤ Φ(t) + 1_{v ≥ t} with t = N/(1+L)
    have hpoint : ∀ x, stdNormalCDF (v x) ≤ stdNormalCDF (N / (1 + L)) + (if v x ≥ N / (1 + L) then 1 else 0) := by
      intro x
      by_cases hx : v x ≥ N / (1 + L)
      · have hle1 : stdNormalCDF (v x) ≤ 1 := stdNormalCDF_le_one (v x)
        have hge0 : 0 ≤ stdNormalCDF (N / (1 + L)) := stdNormalCDF_nonneg _
        simp only [hx, ↓reduceIte]
        linarith
      · have hx' : v x < N / (1 + L) := lt_of_not_ge hx
        have : stdNormalCDF (v x) ≤ stdNormalCDF (N / (1 + L)) :=
          (stdNormalCDF_strictMono.monotone hx'.le)
        simp [hx, this]
    have h_int_le : (∫ x, stdNormalCDF (v x) ∂μn) ≤
        ∫ x, (stdNormalCDF (N / (1 + L)) + (if v x ≥ N / (1 + L) then 1 else 0)) ∂μn := by
      have h_int_rhs : Integrable (fun x => stdNormalCDF (N / (1 + L)) + (if v x ≥ N / (1 + L) then 1 else 0)) μn := by
        exact (integrable_const _).add h_ind_int
      refine MeasureTheory.integral_mono_of_nonneg ?_ h_int_rhs ?_
      · exact Filter.Eventually.of_forall (fun x => stdNormalCDF_nonneg (v x))
      · exact Filter.Eventually.of_forall hpoint
    -- Evaluate the RHS integral.
    have hR :
        (∫ x, (stdNormalCDF (N / (1 + L)) + (if v x ≥ N / (1 + L) then 1 else 0)) ∂μn)
          = stdNormalCDF (N / (1 + L)) + μn.real {x | v x ≥ N / (1 + L)} := by
      rw [MeasureTheory.integral_add (integrable_const _) h_ind_int]
      rw [MeasureTheory.integral_const]
      simp only [smul_eq_mul]
      have h_univ : μn.real Set.univ = 1 := by
        simp only [MeasureTheory.Measure.real, MeasureTheory.IsProbabilityMeasure.measure_univ,
          ENNReal.toReal_one]
      rw [h_univ, one_mul]
      congr 1
      -- The indicator integral equals the measure of the set
      have h_eq : (fun x => if v x ≥ N / (1 + L) then (1 : ℝ) else 0) =
          Set.indicator {x | v x ≥ N / (1 + L)} (fun _ => 1) := by
        ext x
        simp only [Set.indicator, Set.mem_ofPred_eq, ge_iff_le]
      rw [h_eq]
      have h_meas_set : MeasurableSet {x | v x ≥ N / (1 + L)} := hv_meas measurableSet_Ici
      simp only [MeasureTheory.integral_indicator h_meas_set, MeasureTheory.integral_const,
        smul_eq_mul, mul_one, MeasureTheory.Measure.real]
      congr 1
      rw [MeasureTheory.Measure.restrict_apply_univ]
    have : (∫ x, stdNormalCDF (v x) ∂μn) ≤ stdNormalCDF (N / (1 + L)) + μn.real {x | v x ≥ N / (1 + L)} := by
      simpa [hR] using h_int_le
    -- Bound the tail probability by concentration at s0.
    have htail0 : μn {x | v x ≥ N / (1 + L)} ≤ ENNReal.ofReal (1 - stdNormalCDF s0) := by
      have hNlt : N < 0 := lt_of_le_of_ne hN hN0
      have hs0_pos : 0 < s0 := by
        have : 0 < -N := by linarith [hNlt]
        exact div_pos this h1L_pos
      have := h_tail s0 hs0_pos
      -- rewrite N + L*s0 = N/(1+L)
      simpa [hNs0] using this
    have htail0_real : μn.real {x | v x ≥ N / (1 + L)} ≤ 1 - stdNormalCDF s0 := by
      have hne : μn {x | v x ≥ N / (1 + L)} ≠ ⊤ := MeasureTheory.measure_ne_top _ _
      have hne' : ENNReal.ofReal (1 - stdNormalCDF s0) ≠ ⊤ := ENNReal.ofReal_ne_top
      have h_nonneg : 0 ≤ 1 - stdNormalCDF s0 := by linarith [stdNormalCDF_le_one s0]
      have h := (ENNReal.toReal_le_toReal hne hne').mpr htail0
      rw [ENNReal.toReal_ofReal h_nonneg] at h
      exact h
    linarith [this, htail0_real]
  -- Bound the CDF terms by Chernoff.
  have hPhi_left : stdNormalCDF (N / (1 + L)) ≤ Real.exp (-(N ^ 2) / (2 * (1 + L) ^ 2)) := by
    have hneg : N / (1 + L) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hN h1L_pos.le
    have h0 : 0 ≤ -(N / (1 + L)) := by linarith
    have h1 := stdNormalCDF_neg_le_exp_neg_sq_div_two (s := -(N / (1 + L))) h0
    -- Φ(-s) ≤ exp(-s²/2) where s = -N/(1+L)
    -- So Φ(N/(1+L)) ≤ exp(-(N/(1+L))²/2) = exp(-N²/(2(1+L)²))
    rw [neg_neg] at h1
    have h2 : (-(N / (1 + L))) ^ 2 = N ^ 2 / (1 + L) ^ 2 := by
      rw [neg_sq, div_pow]
    rw [h2] at h1
    convert h1 using 2
    field_simp
  have hPhi_tail : 1 - stdNormalCDF s0 ≤ Real.exp (-(N ^ 2) / (2 * (1 + L) ^ 2)) := by
    have hs0' : 0 ≤ s0 := hs0_nonneg
    have hCher := one_sub_stdNormalCDF_le_exp_neg_sq_div_two (s := s0) hs0'
    have hs0_sq : s0 ^ 2 = N ^ 2 / (1 + L) ^ 2 := by
      simp only [s0]
      rw [div_pow, neg_sq]
    rw [hs0_sq] at hCher
    convert hCher using 2
    field_simp
  have : (∫ x, stdNormalCDF (v x) ∂μn) ≤
      Real.exp (-(N ^ 2) / (2 * (1 + L) ^ 2)) + Real.exp (-(N ^ 2) / (2 * (1 + L) ^ 2)) := by
    exact le_trans h_mean_le (by linarith [hPhi_left, hPhi_tail])
  simpa [μn, two_mul] using this

/-! ### Mean–median comparison for `Φ ∘ v` (Euclidean metric)

The same inequality as `mean_median_bound_of_lipschitz`, with the Lipschitz hypothesis taken in
the Euclidean metric on `GaussianSpaceEuc n`, as in the paper.

The median assumption and the conclusion are still stated under the coordinate product Gaussian
`Measure.pi (fun _ => gaussianReal 0 1)`, the measure used by the `D0`-power estimates in
`Gaussian.RobustBorell.DerivativeBound.D0Pow`.
-/

/-- Mean–median comparison for `Φ ∘ v` with a Euclidean Lipschitz hypothesis: if `v` is
`L`-Lipschitz on `GaussianSpaceEuc n`, `N ≤ 0` and `γₙ{v ≤ N} ≥ 1/2`, then
`E_γ[Φ(v)] ≤ 2 exp(-N² / (2(1+L)²))`. -/
lemma mean_median_bound_of_lipschitz_euc {n : ℕ}
    (v : (Fin n → ℝ) → ℝ) (L : ℝ) (hL : 0 < L)
    (hv_meas : Measurable v)
    (hv_lip_euc : LipschitzWith ⟨L, hL.le⟩ (fun x : GaussianSpaceEuc n => v x.ofLp))
    (N : ℝ)
    (hN_med : (1 / 2 : ENNReal) ≤
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))
        {x | v x ≤ N})
    (hN : N ≤ 0) :
    (∫ x, stdNormalCDF (v x) ∂(MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))
      ≤ 2 * Real.exp (-(N ^ 2) / (2 * (1 + L) ^ 2)) := by
  classical
  -- This is the same proof as `mean_median_bound_of_lipschitz`, but the tail bound comes from the
  -- Euclidean/L2 concentration inequality on `GaussianSpaceEuc n`.
  let μn : Measure (Fin n → ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have : IsProbabilityMeasure μn := by
    simpa [μn] using (MeasureTheory.Measure.pi.instIsProbabilityMeasure
      (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))
  by_cases hN0 : N = 0
  · -- Trivial bound: `0 ≤ Φ(v) ≤ 1`, hence the mean is ≤ 1 ≤ 2 = RHS.
    have : IsFiniteMeasure μn := by infer_instance
    have h_int_le_one : (∫ x, stdNormalCDF (v x) ∂μn) ≤ (∫ _x, (1 : ℝ) ∂μn) := by
      refine MeasureTheory.integral_mono_of_nonneg ?_ (MeasureTheory.integrable_const 1) ?_
      · exact Filter.Eventually.of_forall (fun x => stdNormalCDF_nonneg (v x))
      · exact Filter.Eventually.of_forall (fun x => stdNormalCDF_le_one (v x))
    have h_one : (∫ _x, (1 : ℝ) ∂μn) = 1 := by
      simp only [MeasureTheory.integral_const, smul_eq_mul]
      rw [MeasureTheory.Measure.real, MeasureTheory.IsProbabilityMeasure.measure_univ, ENNReal.toReal_one]
      norm_num
    have h_mean_le_one : (∫ x, stdNormalCDF (v x) ∂μn) ≤ 1 := by simpa [h_one] using h_int_le_one
    have hR : (2 : ℝ) * Real.exp (-(N ^ 2) / (2 * (1 + L) ^ 2)) = 2 := by
      simp [hN0]
    have : (∫ x, stdNormalCDF (v x) ∂μn) ≤ 2 := le_trans h_mean_le_one (by norm_num)
    simpa [μn, hR] using this

  -- Let g = v - N so that g has median 0.
  let g : (Fin n → ℝ) → ℝ := fun x => v x - N
  have hg_meas : Measurable g := hv_meas.sub measurable_const

  -- Tail bound from Euclidean concentration.
  have h_tail : ∀ s : ℝ, 0 < s →
      μn {x | v x ≥ N + L * s} ≤ ENNReal.ofReal (1 - stdNormalCDF s) := by
    intro s hs
    let e : (Fin n → ℝ) ≃ᵐ GaussianSpaceEuc n := euclideanToCoord n
    let μe : Measure (GaussianSpaceEuc n) := gaussianMeasureEuc n
    let vE : GaussianSpaceEuc n → ℝ := fun x => v x.ofLp
    let gE : GaussianSpaceEuc n → ℝ := fun x => vE x - N
    have hvE_meas : Measurable vE := hv_lip_euc.continuous.measurable
    have hgE_meas : Measurable gE := hvE_meas.sub measurable_const
    have hgE_lip : LipschitzWith ⟨L, hL.le⟩ gE := by
      intro x y
      simpa [gE, vE] using hv_lip_euc x y

    have hμe : μe = μn.map e := by
      -- `gaussianMeasureEuc` is the pushforward of the coordinate Gaussian.
      simp only [gaussianMeasureEuc_eq_map, coordinateGaussian, μe, e, μn]
    have hmed0_e : (1 / 2 : ENNReal) ≤ μe {x | gE x ≤ 0} := by
      have hA_meas : MeasurableSet {x : GaussianSpaceEuc n | gE x ≤ 0} := by
        have : MeasurableSet (gE ⁻¹' Set.Iic (0 : ℝ)) := hgE_meas measurableSet_Iic
        simpa [Set.preimage, Set.mem_Iic] using this
      have hpre :
          e ⁻¹' {x : GaussianSpaceEuc n | gE x ≤ 0} = {y : Fin n → ℝ | v y ≤ N} := by
        ext y
        simp only [euclideanToCoord, sub_eq_add_neg, add_neg_le_iff_le_add, add_comm, add_zero, Set.preimage_ofPred_eq,
          MeasurableEquiv.toLp_apply, Set.mem_ofPred_eq, e, gE, vE]
      simpa [hμe, Measure.map_apply e.measurable hA_meas, hpre, μn] using hN_med

    have hconc :=
      DerivativeLowerBound.gaussian_concentration_lipschitz_median_zero_euc (n := n) (g := gE) L
        hL hgE_meas hgE_lip hmed0_e s hs
    -- Convert back from `μe` to `μn` and rewrite the event.
    have hA_meas : MeasurableSet {x : GaussianSpaceEuc n | gE x ≥ L * s} := by
      simpa [Set.preimage, Set.mem_Ici, gE] using (hgE_meas measurableSet_Ici)
    have hpre :
        e ⁻¹' {x : GaussianSpaceEuc n | gE x ≥ L * s} = {y : Fin n → ℝ | v y ≥ N + L * s} := by
      ext y
      simp only [euclideanToCoord, sub_eq_add_neg, ge_iff_le, le_add_neg_iff_add_le, add_comm, Set.preimage_ofPred_eq,
        MeasurableEquiv.toLp_apply, Set.mem_ofPred_eq, e, gE, vE]
    -- `μe A = μn (e ⁻¹' A)`.
    have hμe_apply :
        μe {x : GaussianSpaceEuc n | gE x ≥ L * s} =
          μn {y : Fin n → ℝ | v y ≥ N + L * s} := by
      simp only [hμe, ge_iff_le, Measure.map_apply e.measurable hA_meas, hpre]
    simpa [μe, hμe_apply] using hconc

  -- Choose s₀ = (-N)/(1+L), so that N + L*s₀ = N/(1+L) and s₀ ≥ 0.
  have h1L_pos : 0 < 1 + L := by linarith
  let s0 : ℝ := (-N) / (1 + L)
  have hs0_nonneg : 0 ≤ s0 := by
    have : 0 ≤ -N := by linarith
    exact div_nonneg this h1L_pos.le
  have hNs0 : N + L * s0 = N / (1 + L) := by
    simp [s0, div_eq_mul_inv]
    field_simp [ne_of_gt h1L_pos]
    ring

  -- Bound the mean by splitting at `N/(1+L)`.
  have h_mean_le :
      (∫ x, stdNormalCDF (v x) ∂μn) ≤
        stdNormalCDF (N / (1 + L)) + (1 - stdNormalCDF s0) := by
    have h_event_meas : MeasurableSet {x | v x ≥ N / (1 + L)} :=
      hv_meas measurableSet_Ici
    have hone : Integrable (fun _ : Fin n → ℝ => (1 : ℝ)) μn := integrable_const _
    have h_ind_int : Integrable (fun x => if v x ≥ N / (1 + L) then (1 : ℝ) else 0) μn := by
      refine (hone.indicator h_event_meas).congr (Filter.Eventually.of_forall fun x => ?_)
      by_cases hx : v x ≥ N / (1 + L) <;> simp [Set.indicator, hx]
    -- Φ(v) ≤ Φ(t) + 1_{v ≥ t} with t = N/(1+L)
    have hpoint : ∀ x, stdNormalCDF (v x) ≤ stdNormalCDF (N / (1 + L)) + (if v x ≥ N / (1 + L) then 1 else 0) := by
      intro x
      by_cases hx : v x ≥ N / (1 + L)
      · have hle1 : stdNormalCDF (v x) ≤ 1 := stdNormalCDF_le_one (v x)
        have hge0 : 0 ≤ stdNormalCDF (N / (1 + L)) := stdNormalCDF_nonneg _
        simp only [hx, ↓reduceIte]
        linarith
      · have hx' : v x < N / (1 + L) := lt_of_not_ge hx
        have : stdNormalCDF (v x) ≤ stdNormalCDF (N / (1 + L)) :=
          (stdNormalCDF_strictMono.monotone hx'.le)
        simp [hx, this]
    have h_int_le : (∫ x, stdNormalCDF (v x) ∂μn) ≤
        ∫ x, (stdNormalCDF (N / (1 + L)) + (if v x ≥ N / (1 + L) then 1 else 0)) ∂μn := by
      have h_int_rhs : Integrable (fun x => stdNormalCDF (N / (1 + L)) + (if v x ≥ N / (1 + L) then 1 else 0)) μn := by
        exact (integrable_const _).add h_ind_int
      refine MeasureTheory.integral_mono_of_nonneg ?_ h_int_rhs ?_
      · exact Filter.Eventually.of_forall (fun x => stdNormalCDF_nonneg (v x))
      · exact Filter.Eventually.of_forall hpoint
    -- Evaluate the RHS integral.
    have hR :
        (∫ x, (stdNormalCDF (N / (1 + L)) + (if v x ≥ N / (1 + L) then 1 else 0)) ∂μn)
          = stdNormalCDF (N / (1 + L)) + μn.real {x | v x ≥ N / (1 + L)} := by
      rw [MeasureTheory.integral_add (integrable_const _) h_ind_int]
      rw [MeasureTheory.integral_const]
      simp only [smul_eq_mul]
      have h_univ : μn.real Set.univ = 1 := by
        simp only [MeasureTheory.Measure.real, MeasureTheory.IsProbabilityMeasure.measure_univ,
          ENNReal.toReal_one]
      rw [h_univ, one_mul]
      congr 1
      -- The indicator integral equals the measure of the set
      have h_eq : (fun x => if v x ≥ N / (1 + L) then (1 : ℝ) else 0) =
          Set.indicator {x | v x ≥ N / (1 + L)} (fun _ => 1) := by
        ext x
        simp only [Set.indicator, Set.mem_ofPred_eq, ge_iff_le]
      rw [h_eq]
      have h_meas_set : MeasurableSet {x | v x ≥ N / (1 + L)} := hv_meas measurableSet_Ici
      simp only [MeasureTheory.integral_indicator h_meas_set, MeasureTheory.integral_const,
        smul_eq_mul, mul_one, MeasureTheory.Measure.real]
      congr 1
      rw [MeasureTheory.Measure.restrict_apply_univ]
    have : (∫ x, stdNormalCDF (v x) ∂μn) ≤ stdNormalCDF (N / (1 + L)) + μn.real {x | v x ≥ N / (1 + L)} := by
      simpa [hR] using h_int_le
    -- Bound the tail probability by concentration at s0.
    have htail0 : μn {x | v x ≥ N / (1 + L)} ≤ ENNReal.ofReal (1 - stdNormalCDF s0) := by
      have hNlt : N < 0 := lt_of_le_of_ne hN hN0
      have hs0_pos : 0 < s0 := by
        have : 0 < -N := by linarith [hNlt]
        exact div_pos this h1L_pos
      have := h_tail s0 hs0_pos
      -- rewrite N + L*s0 = N/(1+L)
      simpa [hNs0] using this
    have htail0_real : μn.real {x | v x ≥ N / (1 + L)} ≤ 1 - stdNormalCDF s0 := by
      have hne : μn {x | v x ≥ N / (1 + L)} ≠ ⊤ := MeasureTheory.measure_ne_top _ _
      have hne' : ENNReal.ofReal (1 - stdNormalCDF s0) ≠ ⊤ := ENNReal.ofReal_ne_top
      have h_nonneg : 0 ≤ 1 - stdNormalCDF s0 := by linarith [stdNormalCDF_le_one s0]
      have h := (ENNReal.toReal_le_toReal hne hne').mpr htail0
      rw [ENNReal.toReal_ofReal h_nonneg] at h
      exact h
    linarith [this, htail0_real]

  -- Bound the CDF terms by Chernoff.
  have hPhi_left : stdNormalCDF (N / (1 + L)) ≤ Real.exp (-(N ^ 2) / (2 * (1 + L) ^ 2)) := by
    have hneg : N / (1 + L) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hN h1L_pos.le
    have h0 : 0 ≤ -(N / (1 + L)) := by linarith
    have h1 := stdNormalCDF_neg_le_exp_neg_sq_div_two (s := -(N / (1 + L))) h0
    rw [neg_neg] at h1
    have h2 : (-(N / (1 + L))) ^ 2 = N ^ 2 / (1 + L) ^ 2 := by
      rw [neg_sq, div_pow]
    rw [h2] at h1
    convert h1 using 2
    field_simp
  have hPhi_tail : 1 - stdNormalCDF s0 ≤ Real.exp (-(N ^ 2) / (2 * (1 + L) ^ 2)) := by
    have hs0' : 0 ≤ s0 := hs0_nonneg
    have hCher := one_sub_stdNormalCDF_le_exp_neg_sq_div_two (s := s0) hs0'
    have hs0_sq : s0 ^ 2 = N ^ 2 / (1 + L) ^ 2 := by
      simp only [s0]
      rw [div_pow, neg_sq]
    rw [hs0_sq] at hCher
    convert hCher using 2
    field_simp
  have : (∫ x, stdNormalCDF (v x) ∂μn) ≤
      Real.exp (-(N ^ 2) / (2 * (1 + L) ^ 2)) + Real.exp (-(N ^ 2) / (2 * (1 + L) ^ 2)) := by
    exact le_trans h_mean_le (by linarith [hPhi_left, hPhi_tail])
  simpa [μn, two_mul] using this

/-!
### Existence of a median (probability measures)

Several reverse-Hölder / concentration lemmas of the robust Borell proof assume the existence of a
real `M` such that both sublevel and superlevel sets have probability at least `1/2`:

* `μ {x | v x ≤ M} ≥ 1/2`
* `μ {x | v x ≥ M} ≥ 1/2`

This section proves an existence lemma for such an `M` for any measurable `v` under an
arbitrary probability measure.
-/

section Median

open scoped ENNReal

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
variable {v : α → ℝ}

/-- The constant `1/2 : ℝ≥0∞`. -/
private noncomputable def half : ENNReal := (1 / 2 : ENNReal)

private lemma half_pos : (0 : ENNReal) < half := by
  norm_num [half]

private lemma half_eq_one_sub_half : (1 : ENNReal) - half = half := by
  norm_num [half]

private lemma measurableSet_sublevel (hv : Measurable v) (a : ℝ) : MeasurableSet {x : α | v x ≤ a} := by
  simpa [Set.preimage, Set.mem_Iic] using hv (measurableSet_Iic : MeasurableSet (Set.Iic a))

private lemma measurableSet_strictSublevel (hv : Measurable v) (a : ℝ) : MeasurableSet {x : α | v x < a} := by
  simpa [Set.preimage, Set.mem_Iio] using hv (measurableSet_Iio : MeasurableSet (Set.Iio a))

private lemma exists_nat_sublevel_ge_half :
    ∃ N : ℕ, half ≤ μ {x : α | v x ≤ (N : ℝ)} := by
  classical
  let s : ℕ → Set α := fun N => {x : α | v x ≤ (N : ℝ)}
  have hs_mono : Monotone s := by
    intro m n hmn x hx
    have hx' : v x ≤ (m : ℝ) := by simpa [s] using hx
    have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    exact le_trans hx' this
  have hs_univ : (⋃ N : ℕ, s N) = Set.univ := by
    ext x
    constructor
    · intro _; trivial
    · intro _hx
      rcases exists_nat_ge (v x) with ⟨N, hN⟩
      exact Set.mem_iUnion.2 ⟨N, by simpa [s] using hN⟩
  have h_iSup : (⨆ N : ℕ, μ (s N)) = 1 := by
    have := (hs_mono.measure_iUnion : μ (⋃ N : ℕ, s N) = ⨆ N : ℕ, μ (s N))
    have huniv : μ (⋃ N : ℕ, s N) = 1 := by
      simp [hs_univ]
    simpa [huniv] using this.symm
  have : half < ⨆ N : ℕ, μ (s N) := by
    rw [h_iSup]
    norm_num [half]
  rcases lt_iSup_iff.mp this with ⟨N, hN⟩
  exact ⟨N, le_of_lt hN⟩

private lemma exists_nat_sublevel_lt_half (hv : Measurable v) :
    ∃ N : ℕ, μ {x : α | v x ≤ (- (N : ℝ))} < half := by
  classical
  let s : ℕ → Set α := fun N => {x : α | v x ≤ (- (N : ℝ))}
  have hs_anti : Antitone s := by
    intro m n hmn x hx
    have hx' : v x ≤ (- (n : ℝ)) := by simpa [s] using hx
    have : (- (n : ℝ)) ≤ (- (m : ℝ)) := by
      exact neg_le_neg (by exact_mod_cast hmn)
    exact le_trans hx' this
  have hs_meas : ∀ N, NullMeasurableSet (s N) μ := by
    intro N
    exact (measurableSet_sublevel (v := v) hv (- (N : ℝ))).nullMeasurableSet
  have hs_empty : (⋂ N : ℕ, s N) = (∅ : Set α) := by
    ext x
    constructor
    · intro hx
      rcases exists_nat_ge (-v x) with ⟨N, hN⟩
      have hxNp1 : v x ≤ (- ((N + 1 : ℕ) : ℝ)) := by
        have := Set.mem_iInter.1 hx (N + 1)
        simpa [s, Nat.cast_add, Nat.cast_one] using this
      have hx_ge : (- (N : ℝ)) ≤ v x := by linarith
      have hcontra : ¬ (- (N : ℝ)) ≤ (- ((N + 1 : ℕ) : ℝ)) := by
        have : (- ((N + 1 : ℕ) : ℝ)) < (- (N : ℝ)) := by
          exact (neg_lt_neg_iff).2 (by exact_mod_cast Nat.lt_succ_self N)
        exact not_le_of_gt this
      exact (hcontra (le_trans hx_ge hxNp1)).elim
    · intro hx
      cases hx

  -- Contradiction argument using continuity from above.
  by_contra hcontra
  have h_all : ∀ N : ℕ, half ≤ μ (s N) := by
    intro N
    have : ¬ μ (s N) < half := by
      intro hlt
      exact hcontra ⟨N, hlt⟩
    exact le_of_not_gt this
  have h_inf : half ≤ ⨅ N : ℕ, μ (s N) := le_iInf h_all
  have h_iInter : μ (⋂ N : ℕ, s N) = ⨅ N : ℕ, μ (s N) := by
    refine hs_anti.measure_iInter hs_meas ?_
    exact ⟨0, by simp⟩
  have : half ≤ μ (⋂ N : ℕ, s N) := by simpa [h_iInter] using h_inf
  have : (0 : ENNReal) < μ (⋂ N : ℕ, s N) := lt_of_lt_of_le half_pos this
  simpa [hs_empty] using this.ne'

/-- Every measurable real function on a probability space has a median: some `M` with
`μ{v ≤ M} ≥ 1/2` and `μ{v ≥ M} ≥ 1/2`. -/
lemma exists_median_half :
    Measurable v →
      ∃ M : ℝ,
        (1 / 2 : ENNReal) ≤ μ {x : α | v x ≤ M} ∧ (1 / 2 : ENNReal) ≤ μ {x : α | v x ≥ M} := by
  classical
  intro hv
  have half_def : (half : ENNReal) = (1 / 2 : ENNReal) := rfl
  let A : Set ℝ := {a : ℝ | μ {x : α | v x ≤ a} < half}

  have hA_nonempty : A.Nonempty := by
    rcases exists_nat_sublevel_lt_half (μ := μ) (v := v) hv with ⟨N, hN⟩
    refine ⟨- (N : ℝ), ?_⟩
    simpa [A] using hN

  have hA_bddAbove : BddAbove A := by
    rcases exists_nat_sublevel_ge_half (μ := μ) (v := v) with ⟨N, hN⟩
    refine ⟨(N : ℝ), ?_⟩
    intro a ha
    by_contra hlt
    have hmono : μ {x : α | v x ≤ (N : ℝ)} ≤ μ {x : α | v x ≤ a} := by
      refine measure_mono ?_
      intro x hx
      exact le_trans hx (le_of_not_ge hlt)
    have : ¬ μ {x : α | v x ≤ a} < half := by
      exact not_lt_of_ge (le_trans hN hmono)
    exact this (by simpa [A] using ha)

  let M : ℝ := sSup A

  have h_lt (a : ℝ) (ha : a < M) : μ {x : α | v x ≤ a} ≤ half := by
    by_contra h
    have ha_good : half < μ {x : α | v x ≤ a} := lt_of_not_ge h
    have hA_subset : ∀ b ∈ A, b ≤ a := by
      intro b hb
      by_contra hb'
      have hab : a ≤ b := le_of_not_ge hb'
      have hmono : μ {x : α | v x ≤ a} ≤ μ {x : α | v x ≤ b} := by
        refine measure_mono ?_
        intro x hx
        exact le_trans hx hab
      exact (not_lt_of_ge (le_trans (le_of_lt ha_good) hmono)) (by simpa [A] using hb)
    have : M ≤ a := csSup_le hA_nonempty hA_subset
    exact (not_lt_of_ge this) ha

  have h_gt (a : ℝ) (ha : M < a) : half ≤ μ {x : α | v x ≤ a} := by
    by_contra h
    have ha_bad : μ {x : α | v x ≤ a} < half := lt_of_not_ge h
    have : a ∈ A := by simpa [A] using ha_bad
    have : a ≤ M := le_csSup hA_bddAbove this
    exact (not_lt_of_ge this) ha

  have h_le_M : half ≤ μ {x : α | v x ≤ M} := by
    let sN : ℕ → Set α := fun n => {x : α | v x ≤ M + 1 / (n + 1 : ℝ)}
    have hsN_anti : Antitone sN := by
      intro m n hmn x hx
      have hx' : v x ≤ M + 1 / (n + 1 : ℝ) := by simpa [sN] using hx
      have hpos : 0 < (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos _
      have hpos' : 0 < (m + 1 : ℝ) := by exact_mod_cast Nat.succ_pos _
      have hdiv : (1 / (n + 1 : ℝ)) ≤ (1 / (m + 1 : ℝ)) := by
        -- `m ≤ n` implies `m+1 ≤ n+1`, so `1/(n+1) ≤ 1/(m+1)`.
        have : (m + 1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ hmn
        simpa [one_div] using (one_div_le_one_div_of_le hpos' this)
      have : M + 1 / (n + 1 : ℝ) ≤ M + 1 / (m + 1 : ℝ) := by linarith
      exact le_trans hx' this
    have hsN_meas : ∀ n, NullMeasurableSet (sN n) μ := by
      intro n
      exact (measurableSet_sublevel (v := v) hv (M + 1 / (n + 1 : ℝ))).nullMeasurableSet
    have hsN_fin : ∃ n, μ (sN n) ≠ ∞ := ⟨0, by simp⟩
    have hsN_bound : ∀ n, half ≤ μ (sN n) := by
      intro n
      have : M < M + 1 / (n + 1 : ℝ) := by
        have : 0 < (1 / (n + 1 : ℝ)) := by
          have : 0 < (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos _
          exact one_div_pos.2 this
        linarith
      simpa [sN] using h_gt (a := M + 1 / (n + 1 : ℝ)) this
    have hsN_inter : (⋂ n : ℕ, sN n) = {x : α | v x ≤ M} := by
      ext x
      constructor
      · intro hx
        by_contra hxM
        have hxM' : M < v x := lt_of_not_ge hxM
        have hε : 0 < v x - M := sub_pos.2 hxM'
        rcases exists_nat_one_div_lt hε with ⟨n, hn⟩
        have hx_big : M + 1 / (n + 1 : ℝ) < v x := by linarith
        have hx_mem : x ∈ sN n := Set.mem_iInter.1 hx n
        have : v x ≤ M + 1 / (n + 1 : ℝ) := by simpa [sN] using hx_mem
        exact (not_lt_of_ge this) hx_big
      · intro hxM
        refine Set.mem_iInter.2 ?_
        intro n
        have hnonneg : (0 : ℝ) ≤ 1 / (n + 1 : ℝ) := by positivity
        have hxM' : v x ≤ M := by simpa using hxM
        have hM' : M ≤ M + 1 / (n + 1 : ℝ) := by linarith
        have : v x ≤ M + 1 / (n + 1 : ℝ) := le_trans hxM' hM'
        simpa [sN] using this
    have h_meas_inter : μ (⋂ n : ℕ, sN n) = ⨅ n : ℕ, μ (sN n) :=
      hsN_anti.measure_iInter hsN_meas hsN_fin
    have hhalf_le : half ≤ ⨅ n : ℕ, μ (sN n) := le_iInf hsN_bound
    have : half ≤ μ (⋂ n : ℕ, sN n) := by simpa [h_meas_inter] using hhalf_le
    simpa [hsN_inter] using this

  have h_ge_M : half ≤ μ {x : α | v x ≥ M} := by
    have h_lt_M : μ {x : α | v x < M} ≤ half := by
      let sN : ℕ → Set α := fun n => {x : α | v x ≤ M - 1 / (n + 1 : ℝ)}
      have hsN_mono : Monotone sN := by
        intro m n hmn x hx
        have hx' : v x ≤ M - 1 / (m + 1 : ℝ) := by simpa [sN] using hx
        have hpos : 0 < (m + 1 : ℝ) := by exact_mod_cast Nat.succ_pos _
        have hpos' : 0 < (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos _
        have : (m + 1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ hmn
        have hdiv : (1 / (n + 1 : ℝ)) ≤ (1 / (m + 1 : ℝ)) :=
          one_div_le_one_div_of_le hpos (by simpa using this)
        have : M - 1 / (m + 1 : ℝ) ≤ M - 1 / (n + 1 : ℝ) := by linarith
        exact le_trans hx' this
      have hsN_union : (⋃ n : ℕ, sN n) = {x : α | v x < M} := by
        ext x
        constructor
        · intro hx
          rcases Set.mem_iUnion.1 hx with ⟨n, hn⟩
          have : v x ≤ M - 1 / (n + 1 : ℝ) := by simpa [sN] using hn
          have hpos : 0 < 1 / (n + 1 : ℝ) := by
            have : 0 < (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos _
            exact one_div_pos.2 this
          have : v x < M := lt_of_le_of_lt this (by linarith)
          simpa using this
        · intro hxM
          have hε : 0 < M - v x := sub_pos.2 hxM
          rcases exists_nat_one_div_lt hε with ⟨n, hn⟩
          refine Set.mem_iUnion.2 ⟨n, ?_⟩
          have : v x ≤ M - 1 / (n + 1 : ℝ) := by linarith
          simpa [sN] using this
      have hsN_bound : ∀ n, μ (sN n) ≤ half := by
        intro n
        have hlt : M - 1 / (n + 1 : ℝ) < M := by
          have : 0 < (1 / (n + 1 : ℝ)) := by
            have : 0 < (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos _
            exact one_div_pos.2 this
          linarith
        have := h_lt (a := M - 1 / (n + 1 : ℝ)) hlt
        simpa [sN] using this
      have h_meas_union : μ (⋃ n : ℕ, sN n) = ⨆ n : ℕ, μ (sN n) := hsN_mono.measure_iUnion
      have hsup : (⨆ n : ℕ, μ (sN n)) ≤ half := iSup_le hsN_bound
      have : μ (⋃ n : ℕ, sN n) ≤ half := by simpa [h_meas_union] using hsup
      simpa [hsN_union] using this

    have hcompl : {x : α | v x ≥ M} = ({x : α | v x < M}ᶜ) := by
      ext x
      simp
    have hprob : μ ({x : α | v x < M}ᶜ) = 1 - μ {x : α | v x < M} := by
      have hmeas : MeasurableSet {x : α | v x < M} := measurableSet_strictSublevel (v := v) hv M
      have hne : μ {x : α | v x < M} ≠ ∞ := by
        simp
      -- `measure_compl` gives `μ sᶜ = μ univ - μ s`; rewrite `μ univ = 1`.
      simpa [IsProbabilityMeasure.measure_univ (μ := μ)] using (MeasureTheory.measure_compl hmeas hne)
    have hone : half ≤ (1 : ENNReal) - μ {x : α | v x < M} := by
      have hone' : (1 : ENNReal) - half ≤ (1 : ENNReal) - μ {x : α | v x < M} :=
        tsub_le_tsub_left h_lt_M _
      simpa [half_eq_one_sub_half] using hone'
    have : half ≤ μ ({x : α | v x < M}ᶜ) := by
      simpa [hprob] using hone
    simpa [hcompl] using this

  refine ⟨M, ?_, ?_⟩
  · simpa [half_def] using h_le_M
  · simpa [half_def] using h_ge_M

end Median

end Gaussian.RobustBorell
