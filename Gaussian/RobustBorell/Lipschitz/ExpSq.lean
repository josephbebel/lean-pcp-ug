import Gaussian.RobustBorell.Lipschitz.TailMoment
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.IntegrableExpMul
import Gaussian.Calculus.CompleteSquare
import Gaussian.CDF.Basic
import Gaussian.Integrability.ExpAbs

namespace Gaussian.RobustBorell

open Classical
open Real _root_.MeasureTheory ProbabilityTheory

/-!
# Exp-square moments of Lipschitz functions of a Gaussian (median form)

This file proves Lemma 4.4 of Mossel–Neeman, *Robust optimality of Gaussian noise stability*
(`lipschitz_exp_sq_moment_bound`), on the coordinate Gaussian space `Fin n → ℝ`: if `f` is
`L`-Lipschitz with median `M` and `0 ≤ λ`, `λ L² < 1`, then
`E exp(λ f(X)² / 2) ≤ 2 / √(1 - λ L²) · exp(λ M² / (2 (1 - λ L²)))`.

The two ingredients are:
1. A subgaussian moment generating function (MGF) bound derived from the median-form Gaussian
   concentration inequality (`mgf_bound_of_tail`).
2. An explicit Gaussian integral for `E[exp(aZ + bZ²)]` with `Z ~ N(0,1)` and `b < 1/2`
   (`gaussianReal_integral_exp_linear_add_quadratic`), used after writing `exp(λu²/2)` as a
   Gaussian mixture of exponentials `exp(√λ u z)`.
-/

noncomputable section

namespace LipschitzExpSq

/-- For b < 1/2, we have 1 - 2b > 0. -/
lemma one_sub_two_b_pos (b : ℝ) (hb : b < 1 / 2) : 0 < 1 - 2 * b := by linarith

/-- For b < 1/2, we have √(1 - 2b) ≠ 0. -/
lemma sqrt_one_sub_two_b_ne (b : ℝ) (hb : b < 1 / 2) : Real.sqrt (1 - 2 * b) ≠ 0 :=
  Real.sqrt_ne_zero'.mpr (one_sub_two_b_pos b hb)

/-- Algebraic identity: c = 1/2 - b implies 2c = 1 - 2b. -/
lemma two_c_eq (b c : ℝ) (hc : c = 1 / 2 - b) : 2 * c = 1 - 2 * b := by
  simp [hc]; ring

/-- The exponent transformation: a²/(4c) = a²/(2(1 - 2b)) when c = 1/2 - b. -/
lemma exp_coeff_eq (a b c : ℝ) (hc_pos : 0 < c) (hc : c = 1 / 2 - b) :
    a ^ 2 / (4 * c) = a ^ 2 / (2 * (1 - 2 * b)) := by
  have h2c : 2 * c = 1 - 2 * b := two_c_eq b c hc
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hden_ne : 1 - 2 * b ≠ 0 := by linarith [hc, hc_pos]
  have h4c : 4 * c = 2 * (2 * c) := by ring
  rw [h4c, h2c]

/-- The front factor identity: (√(2π))⁻¹ * √(π/c) = 1/√(1 - 2b) when c = 1/2 - b > 0. -/
lemma front_factor_eq (b c : ℝ) (hc_pos : 0 < c) (hc : c = 1 / 2 - b) :
    (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.pi / c) = 1 / Real.sqrt (1 - 2 * b) := by
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hdenpos : 0 < 1 - 2 * b := by linarith [hc, hc_pos]
  have hsqrt_den_ne : Real.sqrt (1 - 2 * b) ≠ 0 := Real.sqrt_ne_zero'.mpr hdenpos
  have hsqrt_pi_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hsqrt_c_ne : Real.sqrt c ≠ 0 := Real.sqrt_ne_zero'.mpr hc_pos
  have hsqrt_2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ) < 2)
  have hpi_nonneg : 0 ≤ Real.pi := le_of_lt Real.pi_pos
  have hc_nonneg : 0 ≤ c := hc_pos.le
  have h2_nonneg : (0:ℝ) ≤ 2 := by norm_num
  -- Rewrite √(π/c) = √π / √c and √(2π) = √2 * √π
  rw [Real.sqrt_div hpi_nonneg, Real.sqrt_mul h2_nonneg Real.pi]
  field_simp
  -- It remains to show `√(1 - 2b) = √2 * √c`, i.e. `√(2c) = √(1 - 2b)`.
  have h2c : 2 * c = 1 - 2 * b := two_c_eq b c hc
  rw [← h2c, Real.sqrt_mul h2_nonneg c]

/-- Explicit Gaussian integral E[exp(aZ + bZ²)] for Z ~ N(0,1) with b < 1/2. -/
lemma gaussianReal_integral_exp_linear_add_quadratic (a b : ℝ) (hb : b < 1 / 2) :
    (∫ z : ℝ, Real.exp (a * z + b * z ^ 2) ∂(ProbabilityTheory.gaussianReal 0 1)) =
      (1 / Real.sqrt (1 - 2 * b)) * Real.exp (a ^ 2 / (2 * (1 - 2 * b))) := by
  let μStd : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  have hv : (1 : NNReal) ≠ 0 := one_ne_zero
  have hμStd : μStd = volume.withDensity (ProbabilityTheory.gaussianPDF 0 1) := by
    simp [μStd, ProbabilityTheory.gaussianReal_of_var_ne_zero 0 hv]
  have hpdf_lt_top : ∀ᵐ x ∂(volume : Measure ℝ), ProbabilityTheory.gaussianPDF 0 1 x < ⊤ :=
    ae_of_all _ (fun _ => ProbabilityTheory.gaussianPDF_lt_top)

  -- Set the quadratic coefficient c = 1/2 - b > 0
  set c : ℝ := (1 / 2 : ℝ) - b with hc_def
  have hc_pos : 0 < c := by linarith
  have hc_ne : c ≠ 0 := hc_pos.ne'

  -- Step 1: Rewrite the integral using the density
  have h1 : ∫ z, Real.exp (a * z + b * z ^ 2) ∂μStd =
      ∫ z, (ProbabilityTheory.gaussianPDF 0 1 z).toReal * Real.exp (a * z + b * z ^ 2)
        ∂(volume : Measure ℝ) := by
    have := integral_withDensity_eq_integral_toReal_smul
      (ProbabilityTheory.measurable_gaussianPDF 0 1) hpdf_lt_top
      (fun z : ℝ => Real.exp (a * z + b * z ^ 2))
    simpa [hμStd, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using this

  -- Step 2: Combine PDF with the exponential
  have h2 : ∫ z, (ProbabilityTheory.gaussianPDF 0 1 z).toReal * Real.exp (a * z + b * z ^ 2)
        ∂(volume : Measure ℝ) =
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ z : ℝ, Real.exp (-c * z ^ 2 + a * z) ∂(volume : Measure ℝ) := by
    have heq : ∀ z : ℝ,
        (ProbabilityTheory.gaussianPDF 0 1 z).toReal * Real.exp (a * z + b * z ^ 2) =
          (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-c * z ^ 2 + a * z) := by
      intro z
      simp only [ProbabilityTheory.toReal_gaussianPDF, ProbabilityTheory.gaussianPDFReal,
        sub_zero]
      -- gaussianPDFReal 0 1 z = (√(2π))⁻¹ * exp(-z²/2)
      simp only [NNReal.coe_one, mul_one]
      rw [mul_assoc, ← Real.exp_add]
      congr 1
      -- Since c = 1/2 - b, we have -c = b - 1/2, so -cz² + az = (b - 1/2)z² + az = bz² - z²/2 + az
      simp only [hc_def]
      ring_nf
    conv_lhs => arg 2; ext z; rw [heq z]
    exact integral_const_mul _ _

  -- Step 3: Complete the square
  set m : ℝ := a / (2 * c) with hm_def

  have h3 : (∫ z : ℝ, Real.exp (-c * z ^ 2 + a * z) ∂(volume : Measure ℝ)) =
      Real.exp (a ^ 2 / (4 * c)) * (∫ z : ℝ, Real.exp (-c * z ^ 2) ∂(volume : Measure ℝ)) := by
    have hsq : ∀ z : ℝ, -c * z ^ 2 + a * z = -c * (z - m) ^ 2 + a ^ 2 / (4 * c) := by
      intro z
      simp only [m]
      exact Gaussian.complete_square a c z hc_ne
    calc (∫ z : ℝ, Real.exp (-c * z ^ 2 + a * z) ∂(volume : Measure ℝ))
        = ∫ z : ℝ, Real.exp (-c * (z - m) ^ 2 + a ^ 2 / (4 * c)) ∂(volume : Measure ℝ) := by
            refine MeasureTheory.integral_congr_ae ?_
            filter_upwards with z
            rw [hsq z]
      _ = ∫ z : ℝ, Real.exp (a ^ 2 / (4 * c)) * Real.exp (-c * (z - m) ^ 2) ∂(volume : Measure ℝ) := by
            refine MeasureTheory.integral_congr_ae ?_
            filter_upwards with z
            rw [Real.exp_add, mul_comm]
      _ = Real.exp (a ^ 2 / (4 * c)) * ∫ z : ℝ, Real.exp (-c * (z - m) ^ 2) ∂(volume : Measure ℝ) :=
            integral_const_mul _ _
      _ = Real.exp (a ^ 2 / (4 * c)) * ∫ z : ℝ, Real.exp (-c * z ^ 2) ∂(volume : Measure ℝ) := by
            exact congrArg (fun z : ℝ => Real.exp (a ^ 2 / (4 * c)) * z)
              (integral_sub_right_eq_self (μ := volume) (fun z => Real.exp (-c * z ^ 2)) m)

  -- Step 4: Evaluate the Gaussian integral ∫ exp(-cz²) = √(π/c)
  have hgauss : (∫ z : ℝ, Real.exp (-c * z ^ 2) ∂(volume : Measure ℝ)) = Real.sqrt (Real.pi / c) :=
    integral_gaussian c

  -- Step 5: Combine everything
  have hfront := front_factor_eq b c hc_pos hc_def
  have hexp := exp_coeff_eq a b c hc_pos hc_def

  calc (∫ z : ℝ, Real.exp (a * z + b * z ^ 2) ∂μStd)
      = (Real.sqrt (2 * Real.pi))⁻¹ * ∫ z : ℝ, Real.exp (-c * z ^ 2 + a * z) ∂(volume : Measure ℝ) := by
          rw [h1, h2]
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (a ^ 2 / (4 * c)) *
          ∫ z : ℝ, Real.exp (-c * z ^ 2) ∂(volume : Measure ℝ)) := by
          rw [h3]
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (a ^ 2 / (4 * c)) * Real.sqrt (Real.pi / c)) := by
          rw [hgauss]
    _ = (1 / Real.sqrt (1 - 2 * b)) * Real.exp (a ^ 2 / (2 * (1 - 2 * b))) := by
          rw [mul_comm (Real.exp _) (Real.sqrt _), ← mul_assoc, hfront, hexp]


/-! ### MGF bound from tail concentration -/

/-- The standard Gaussian MGF: E[exp(t L Z)] = exp(L² t² / 2) for Z ~ N(0,1). -/
lemma std_gaussian_mgf (L t : ℝ) :
    (∫ z : ℝ, Real.exp (t * (L * z)) ∂(ProbabilityTheory.gaussianReal 0 1)) =
      Real.exp (L ^ 2 * t ^ 2 / 2) := by
  have := congrArg (fun f => f (t * L))
    (ProbabilityTheory.mgf_fun_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal)))
  simpa [ProbabilityTheory.mgf, pow_two, mul_assoc, mul_left_comm, mul_comm, add_assoc,
    add_left_comm, add_comm, zero_mul] using this

/-- E[exp(L² t² / 2)] ≥ 1 for any L, t. -/
lemma std_gaussian_mgf_ge_one (L t : ℝ) : (1 : ℝ) ≤ Real.exp (L ^ 2 * t ^ 2 / 2) := by
  have : 0 ≤ L ^ 2 * t ^ 2 / 2 := by nlinarith [sq_nonneg L, sq_nonneg t]
  simpa using Real.one_le_exp this

/-- The integrability of exp(tLZ) under standard Gaussian. -/
lemma integrable_exp_tLZ (L t : ℝ) :
    Integrable (fun z : ℝ => Real.exp (t * (L * z))) (ProbabilityTheory.gaussianReal 0 1) := by
  simpa [mul_assoc, mul_left_comm, mul_comm] using
    (ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal)) (t * L))

/-- MGF bound from a Gaussian tail bound: if `μ{X ≥ L s} ≤ 1 - Φ(s)` for all `s > 0`, then for
`t ≥ 0` (with `exp(tX)` integrable), `E[exp(tX)] ≤ 2 exp(L² t² / 2)`.

The proof compares the layer-cake integrals of `exp(tX)` and `exp(tLZ)`, `Z ~ N(0,1)`: on `(0,1]`
the level-set measure of `exp(tX)` is at most `1`, and on `(1,∞)` the tail bound dominates it by
that of `exp(tLZ)`. This gives `E[exp(tX)] ≤ 1 + E[exp(tLZ)] ≤ 2 E[exp(tLZ)]`. -/
lemma mgf_bound_of_tail {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (X : α → ℝ) (L : ℝ) (hL : 0 < L)
    (hX_meas : Measurable X)
    (h_tail : ∀ s : ℝ, 0 < s → μ {x | X x ≥ L * s} ≤ ENNReal.ofReal (1 - stdNormalCDF s))
    (t : ℝ) (ht : 0 ≤ t)
    (hX_int : Integrable (fun x => Real.exp (t * X x)) μ) :
    ∫ x, Real.exp (t * X x) ∂μ ≤ 2 * Real.exp (L ^ 2 * t ^ 2 / 2) := by
  classical
  by_cases ht0 : t = 0
  · subst ht0
    simp only [zero_mul, Real.exp_zero]
    have h1 : (∫ _ : α, (1 : ℝ) ∂μ) = 1 := by
      simp only [integral_const, smul_eq_mul, mul_one, Measure.real, measure_univ,
        ENNReal.toReal_one]
    rw [h1]
    norm_num

  have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)

  -- We prove the sharper intermediate bound
  --   `E[exp(tX)] ≤ 1 + E[exp(tLZ)] = 1 + exp(L²t²/2)`,
  -- by comparing tail integrals (layercake) for `exp(tX)` and `exp(tLZ)`.
  let μStd : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  have : IsProbabilityMeasure μStd := by infer_instance

  let FX : α → ℝ := fun x => Real.exp (t * X x)
  let FZ : ℝ → ℝ := fun z => Real.exp (t * (L * z))

  have hFX_nn : 0 ≤ᵐ[μ] FX := ae_of_all _ (fun _ => Real.exp_nonneg _)
  have hFZ_nn : 0 ≤ᵐ[μStd] FZ := ae_of_all _ (fun _ => Real.exp_nonneg _)
  have hFX_meas : Measurable FX := by fun_prop
  have hFZ_meas : Measurable FZ := by fun_prop
  have hFZ_int : Integrable FZ μStd := integrable_exp_tLZ L t

  have h_layer_X :
      (∫ x, FX x ∂μ) = ∫ u in Set.Ioi (0 : ℝ), μ.real {x : α | u < FX x} := by
    simpa [FX] using (hX_int.integral_eq_integral_meas_lt hFX_nn)
  have h_layer_Z :
      (∫ z, FZ z ∂μStd) = ∫ u in Set.Ioi (0 : ℝ), μStd.real {z : ℝ | u < FZ z} := by
    simpa [FZ] using (hFZ_int.integral_eq_integral_meas_lt hFZ_nn)

  have h_int_Ioc :
      (∫ u in Set.Ioc (0 : ℝ) 1, μ.real {x : α | u < FX x}) ≤ 1 := by
    -- The integrand is bounded by `1` since `μ` is a probability measure.
    have hle : (fun u : ℝ => μ.real {x : α | u < FX x}) ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)]
        fun _ : ℝ => (1 : ℝ) := by
      refine ae_of_all _ (fun u => ?_)
      exact measureReal_le_one
    have hmeas : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
      simp
    have hle' :
        (∫ u in Set.Ioc (0 : ℝ) 1, μ.real {x : α | u < FX x}) ≤
          ∫ u in Set.Ioc (0 : ℝ) 1, (1 : ℝ) := by
      refine MeasureTheory.integral_mono_of_nonneg ?_ hmeas ?_
      · refine ae_of_all _ (fun _ => ?_)
        exact measureReal_nonneg
      · filter_upwards [hle] with u hu
        exact hu
    simpa using (hle'.trans_eq (by simp))

  have h_pointwise_tail (u : ℝ) (hu1 : 1 < u) :
      μ.real {x : α | u < FX x} ≤ μStd.real {z : ℝ | u < FZ z} := by
    have hu_pos : 0 < u := lt_trans (by linarith) hu1
    -- Set `s = log u / (tL)` so `L*s = log u / t`.
    set s : ℝ := Real.log u / (t * L) with hs_def
    have hs_pos : 0 < s := by
      have hlog_pos : 0 < Real.log u := Real.log_pos hu1
      have htL_pos : 0 < t * L := mul_pos ht_pos hL
      exact div_pos hlog_pos htL_pos
    have hs_nonneg : 0 ≤ s := hs_pos.le

    have hLs : L * s = Real.log u / t := by
      have ht_ne : t ≠ 0 := ht0
      have hL_ne : L ≠ 0 := hL.ne'
      simp only [s]
      field_simp

    -- From `u < exp(tX)` we get `log u / t < X`.
    have hsubset :
        {x : α | u < FX x} ⊆ {x : α | X x ≥ L * s} := by
      intro x hx
      have hlog_lt : Real.log u < t * X x := by
        have := (Real.log_lt_iff_lt_exp hu_pos).2 hx
        linarith
      have hdiv : Real.log u / t < X x := by
        rw [div_lt_iff₀ ht_pos]
        linarith
      have hLs_lt : L * s < X x := by
        rw [hLs]
        exact hdiv
      exact le_of_lt hLs_lt

    have hμ_le_enn :
        μ {x : α | X x ≥ L * s} ≤ ENNReal.ofReal (1 - stdNormalCDF s) :=
      h_tail s hs_pos
    have hs_cdf : 0 ≤ 1 - stdNormalCDF s := sub_nonneg.2 (stdNormalCDF_le_one s)
    have hμ_le_real :
        μ.real {x : α | X x ≥ L * s} ≤ 1 - stdNormalCDF s :=
      ENNReal.toReal_le_of_le_ofReal hs_cdf hμ_le_enn

    have hμ_event :
        μ.real {x : α | u < FX x} ≤ 1 - stdNormalCDF s :=
      (MeasureTheory.measureReal_mono hsubset).trans hμ_le_real

    -- Identify the Gaussian event: `{z | u < exp(t(L z))} = Ioi s`.
    have hsetZ :
        {z : ℝ | u < FZ z} = Set.Ioi s := by
      ext z
      have htL_pos : 0 < t * L := mul_pos ht_pos hL
      constructor
      · intro hz
        have hlog_lt : Real.log u < t * (L * z) := by
          have := (Real.log_lt_iff_lt_exp hu_pos).2 hz
          linarith
        have hdiv : Real.log u / (t * L) < z := by
          have hmul : Real.log u < z * (t * L) := by linarith
          exact (div_lt_iff₀ htL_pos).mpr hmul
        simp only [s] at hdiv ⊢
        exact hdiv
      · intro hz
        have hsz : s < z := hz
        have hlog_lt : Real.log u < t * (L * z) := by
          have hdiv : Real.log u / (t * L) < z := by
            simp only [s] at hsz
            exact hsz
          have hmul : Real.log u < z * (t * L) := (div_lt_iff₀ htL_pos).mp hdiv
          linarith
        exact (Real.log_lt_iff_lt_exp hu_pos).mp hlog_lt

    have hZ_tail : μStd.real (Set.Ioi s) = 1 - stdNormalCDF s := by
      simpa [μStd] using (stdNormalCDF_Ioi (t := s))
    have hZ_event :
        μStd.real {z : ℝ | u < FZ z} = 1 - stdNormalCDF s := by
      simpa [hsetZ] using hZ_tail

    simpa [hZ_event] using hμ_event

  have h_int_Ioi :
      (∫ u in Set.Ioi (1 : ℝ), μ.real {x : α | u < FX x}) ≤
        ∫ u in Set.Ioi (1 : ℝ), μStd.real {z : ℝ | u < FZ z} := by
    have hle : (fun u : ℝ => μ.real {x : α | u < FX x}) ≤ᵐ[volume.restrict (Set.Ioi (1 : ℝ))]
        fun u : ℝ => μStd.real {z : ℝ | u < FZ z} := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact h_pointwise_tail u hu
    have hnonneg1 :
        0 ≤ᵐ[volume.restrict (Set.Ioi (1 : ℝ))] fun u : ℝ => μ.real {x : α | u < FX x} :=
      ae_of_all _ (fun _ => measureReal_nonneg)
    have hnonneg2 :
        0 ≤ᵐ[volume.restrict (Set.Ioi (1 : ℝ))] fun u : ℝ => μStd.real {z : ℝ | u < FZ z} :=
      ae_of_all _ (fun _ => measureReal_nonneg)
    have hinter :
        Integrable (fun u : ℝ => μStd.real {z : ℝ | u < FZ z}) (volume.restrict (Set.Ioi (1 : ℝ))) := by
      -- The tail function is antitone, hence measurable, and its integral over `Ioi 1` is at most
      -- its integral over `Ioi 0`, which is finite by the layer-cake formula.
      refine ⟨?_, ?_⟩
      · -- AEStronglyMeasurable: the function is measurable
        refine Measurable.aestronglyMeasurable ?_
        refine Measurable.ennreal_toReal ?_
        exact Antitone.measurable (fun _ _ hst => measure_mono (fun _ h => lt_of_le_of_lt hst h))
      · -- HasFiniteIntegral: bounded by the layercake integral on Ioi 0
        have hfin : (∫⁻ u in Set.Ioi (0 : ℝ), μStd {z : ℝ | u < FZ z}) < ⊤ := by
          have := lintegral_eq_lintegral_meas_lt μStd hFZ_nn hFZ_int.aemeasurable
          rw [← this]
          exact hFZ_int.lintegral_lt_top
        have hmono : (∫⁻ u in Set.Ioi (1 : ℝ), ‖μStd.real {z : ℝ | u < FZ z}‖ₑ) ≤
            ∫⁻ u in Set.Ioi (0 : ℝ), μStd {z : ℝ | u < FZ z} := by
          refine lintegral_mono_set (Set.Ioi_subset_Ioi (by linarith : (0:ℝ) ≤ 1)) |>.trans ?_
          refine lintegral_mono (fun u => ?_)
          rw [enorm_eq_ofReal measureReal_nonneg]
          exact ENNReal.ofReal_toReal_le
        exact lt_of_le_of_lt hmono hfin
    exact MeasureTheory.integral_mono_of_nonneg hnonneg1 hinter (by
      filter_upwards [hle] with u hu; exact hu)

  -- Assemble the bounds using the layercake identities.
  have hX_le_one_plus :
      (∫ x, FX x ∂μ) ≤ 1 + ∫ z, FZ z ∂μStd := by
    rw [h_layer_X]
    -- Compare integrals over `Ioi 0` by splitting at `1`.
    have hIoi_split :
        (∫ u in Set.Ioi (0 : ℝ), μ.real {x : α | u < FX x}) ≤
          (∫ u in Set.Ioc (0 : ℝ) 1, (1 : ℝ)) +
          (∫ u in Set.Ioi (1 : ℝ), μStd.real {z : ℝ | u < FZ z}) := by
      -- Use that on `Ioc 0 1` the integrand is ≤ 1, and on `Ioi 1` it is ≤ the Gaussian integrand.
      have hsplit :
          (∫ u in Set.Ioi (0 : ℝ), μ.real {x : α | u < FX x}) =
            (∫ u in Set.Ioc (0 : ℝ) 1, μ.real {x : α | u < FX x}) +
            (∫ u in Set.Ioi (1 : ℝ), μ.real {x : α | u < FX x}) := by
        -- Decompose `Ioi 0` into `Ioc 0 1` and `Ioi 1` (up to the null boundary).
        have hdecomp :
            Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
          ext u; constructor <;> intro hu
          · by_cases hu1 : u ≤ 1
            · exact Or.inl ⟨hu, hu1⟩
            · exact Or.inr (lt_of_not_ge hu1)
          · rcases hu with hu | hu
            · exact hu.1
            · have h01 : (0 : ℝ) < 1 := by norm_num
              exact lt_trans h01 hu
        have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi (1 : ℝ)) := by
          refine Set.disjoint_left.2 (fun u hu0 hu1 => ?_)
          exact (not_lt_of_ge hu0.2) hu1
        have hIoc_meas : MeasurableSet (Set.Ioc (0 : ℝ) 1) := measurableSet_Ioc
        have hIoi_meas : MeasurableSet (Set.Ioi (1 : ℝ)) := measurableSet_Ioi
        have hFX_layer_meas : Measurable (fun u => μ.real {x | u < FX x}) :=
          Antitone.measurable (fun _ _ hst => measureReal_mono (fun _ h => lt_of_le_of_lt hst h))
        have hFX_layer_int : IntegrableOn (fun u => μ.real {x | u < FX x}) (Set.Ioi 0) volume := by
          refine ⟨hFX_layer_meas.aestronglyMeasurable, ?_⟩
          have hle : ∀ u, ‖μ.real {x | u < FX x}‖ₑ ≤ μ {x | u < FX x} := fun u => by
            rw [enorm_eq_ofReal measureReal_nonneg]
            exact ENNReal.ofReal_toReal_le
          refine lt_of_le_of_lt (lintegral_mono (fun u => hle u)) ?_
          have := lintegral_eq_lintegral_meas_lt μ hFX_nn hX_int.aemeasurable
          rw [← this]
          exact hX_int.lintegral_lt_top
        have hint1 : IntegrableOn (fun u => μ.real {x | u < FX x}) (Set.Ioc 0 1) volume :=
          hFX_layer_int.mono_set Set.Ioc_subset_Ioi_self
        have hint2 : IntegrableOn (fun u => μ.real {x | u < FX x}) (Set.Ioi 1) volume :=
          hFX_layer_int.mono_set (Set.Ioi_subset_Ioi (by linarith : (0:ℝ) ≤ 1))
        rw [hdecomp]
        simpa using
          (setIntegral_union (μ := (volume : Measure ℝ)) (s := Set.Ioc (0 : ℝ) 1) (t := Set.Ioi (1 : ℝ))
            (f := fun u : ℝ => μ.real {x : α | u < FX x}) hdisj hIoi_meas hint1 hint2)
      have h1' :
          (∫ u in Set.Ioc (0 : ℝ) 1, μ.real {x : α | u < FX x}) ≤
            (∫ u in Set.Ioc (0 : ℝ) 1, (1 : ℝ)) := by
        have hle : (fun u : ℝ => μ.real {x : α | u < FX x}) ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)]
            fun _ : ℝ => (1 : ℝ) := by
          refine ae_of_all _ (fun _ => measureReal_le_one)
        have hint : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
          simp only [integrable_const]
        refine MeasureTheory.integral_mono_of_nonneg ?_ hint ?_
        · exact ae_of_all _ (fun _ => measureReal_nonneg)
        · filter_upwards [hle] with u hu; exact hu
      have h2' :
          (∫ u in Set.Ioi (1 : ℝ), μ.real {x : α | u < FX x}) ≤
            (∫ u in Set.Ioi (1 : ℝ), μStd.real {z : ℝ | u < FZ z}) := h_int_Ioi
      calc
        (∫ u in Set.Ioi (0 : ℝ), μ.real {x : α | u < FX x})
            = (∫ u in Set.Ioc (0 : ℝ) 1, μ.real {x : α | u < FX x}) +
              (∫ u in Set.Ioi (1 : ℝ), μ.real {x : α | u < FX x}) := hsplit
        _ ≤ (∫ u in Set.Ioc (0 : ℝ) 1, (1 : ℝ)) +
              (∫ u in Set.Ioi (1 : ℝ), μStd.real {z : ℝ | u < FZ z}) :=
              add_le_add h1' h2'
    -- Compare `∫_{Ioi 1} g` with `∫_{Ioi 0} g`.
    have hFZ_layer_int : IntegrableOn (fun u => μStd.real {z | u < FZ z}) (Set.Ioi 0) volume := by
      refine ⟨?_, ?_⟩
      · exact Measurable.aestronglyMeasurable
          (Antitone.measurable (fun _ _ hst => measureReal_mono (fun _ h => lt_of_le_of_lt hst h)))
      · have hle : ∀ u, ‖μStd.real {z | u < FZ z}‖ₑ ≤ μStd {z | u < FZ z} := fun u => by
          rw [enorm_eq_ofReal measureReal_nonneg]
          exact ENNReal.ofReal_toReal_le
        refine lt_of_le_of_lt (lintegral_mono (fun u => hle u)) ?_
        have := lintegral_eq_lintegral_meas_lt μStd hFZ_nn hFZ_int.aemeasurable
        rw [← this]
        exact hFZ_int.lintegral_lt_top
    have hmono :
        (∫ u in Set.Ioi (1 : ℝ), μStd.real {z : ℝ | u < FZ z}) ≤
          (∫ u in Set.Ioi (0 : ℝ), μStd.real {z : ℝ | u < FZ z}) := by
      refine MeasureTheory.setIntegral_mono_set ?_ ?_ ?_
      · -- IntegrableOn on the larger set Ioi 0
        exact hFZ_layer_int
      · -- Nonnegative on Ioi 0
        exact ae_of_all _ (fun _ => measureReal_nonneg)
      · -- Ioi 1 ⊆ Ioi 0 a.e.
        exact Filter.Eventually.of_forall (Set.Ioi_subset_Ioi (by linarith : (0:ℝ) ≤ 1))
    calc
      (∫ u in Set.Ioi (0 : ℝ), μ.real {x : α | u < FX x})
          ≤ (∫ u in Set.Ioc (0 : ℝ) 1, (1 : ℝ)) +
              (∫ u in Set.Ioi (1 : ℝ), μStd.real {z : ℝ | u < FZ z}) := hIoi_split
      _ ≤ (∫ u in Set.Ioc (0 : ℝ) 1, (1 : ℝ)) +
              (∫ u in Set.Ioi (0 : ℝ), μStd.real {z : ℝ | u < FZ z}) :=
              add_le_add (le_refl _) hmono
      _ = 1 + (∫ u in Set.Ioi (0 : ℝ), μStd.real {z : ℝ | u < FZ z}) := by
              have h1 : (∫ u in Set.Ioc (0 : ℝ) 1, (1 : ℝ)) = 1 := by
                rw [integral_const, smul_eq_mul, mul_one]
                rw [Measure.real, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
                rw [Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith : (0:ℝ) ≤ 1 - 0)]
                ring
              rw [h1]
      _ = 1 + (∫ z, FZ z ∂μStd) := by rw [← h_layer_Z]

  -- Convert to the desired bound and use the Gaussian MGF.
  have hmgf : (∫ z, FZ z ∂μStd) = Real.exp (L ^ 2 * t ^ 2 / 2) := by
    simpa [FZ] using std_gaussian_mgf L t
  have hmgf_ge1 : (1 : ℝ) ≤ Real.exp (L ^ 2 * t ^ 2 / 2) := std_gaussian_mgf_ge_one L t
  have hsum_le : 1 + Real.exp (L ^ 2 * t ^ 2 / 2) ≤ 2 * Real.exp (L ^ 2 * t ^ 2 / 2) := by
    linarith
  have : (∫ x, FX x ∂μ) ≤ 2 * Real.exp (L ^ 2 * t ^ 2 / 2) := by
    have h' : (∫ x, FX x ∂μ) ≤ 1 + Real.exp (L ^ 2 * t ^ 2 / 2) := by
      simpa [hmgf] using hX_le_one_plus
    exact h'.trans hsum_le
  simpa [FX] using this


/-! ### Subgaussian exp-square moment via Gaussian mixture -/

/-- Exp-square moment from two-sided Gaussian tail bounds: if `μ{X ≥ L s}` and `μ{-X ≥ L s}` are
at most `1 - Φ(s)` for all `s > 0`, every `exp(tX)` is integrable, and `0 < λ` with `λ L² < 1`,
then `exp(λ X² / 2)` is integrable and `E[exp(λ X² / 2)] ≤ 2 / √(1 - λ L²)`.

Proof (Gaussian mixture and Fubini): `exp(λu²/2) = E_z[exp(√λ u z)]` for `z ~ N(0,1)`, so
`E[exp(λX²/2)] = E_z E_x[exp(√λ z X)]`. By `mgf_bound_of_tail` (applied to `X` or `-X` according
to the sign of `z`), `E_x[exp(√λ z X)] ≤ 2 exp(λ L² z² / 2)`, and integrating over `z` gives
`2 / √(1 - λ L²)`. -/
lemma subgaussian_exp_sq_integrable {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (X : α → ℝ) (L : ℝ) (hL : 0 < L)
    (hX_meas : Measurable X)
    (h_tail : ∀ s : ℝ, 0 < s → μ {x | X x ≥ L * s} ≤ ENNReal.ofReal (1 - stdNormalCDF s))
    (h_tail_neg : ∀ s : ℝ, 0 < s → μ {x | -X x ≥ L * s} ≤ ENNReal.ofReal (1 - stdNormalCDF s))
    (hX_int : ∀ t : ℝ, Integrable (fun x => Real.exp (t * X x)) μ)
    (lambda : ℝ) (hlambda0 : 0 < lambda) (hlambda : lambda * L ^ 2 < 1) :
    Integrable (fun x => Real.exp (lambda * (X x) ^ 2 / 2)) μ ∧
    ∫ x, Real.exp (lambda * (X x) ^ 2 / 2) ∂μ ≤ 2 / Real.sqrt (1 - lambda * L ^ 2) := by
  classical
  let μStd : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  have : IsProbabilityMeasure μStd := by infer_instance

  have hb' : lambda * L ^ 2 / 2 < 1 / 2 := by linarith
  have hμStd_int :
      Integrable (fun z : ℝ => (2 : ℝ) * Real.exp ((lambda * L ^ 2 / 2) * z ^ 2)) μStd := by
    -- Use the explicit evaluation of the Gaussian integral (nonzero, hence integrable).
    have hval :
        (∫ z : ℝ, (2 : ℝ) * Real.exp ((lambda * L ^ 2 / 2) * z ^ 2) ∂μStd) =
          2 * (1 / Real.sqrt (1 - lambda * L ^ 2)) := by
      have h0 :=
        gaussianReal_integral_exp_linear_add_quadratic (a := (0 : ℝ)) (b := lambda * L ^ 2 / 2) hb'
      have h1 : 1 - 2 * (lambda * L ^ 2 / 2) = 1 - lambda * L ^ 2 := by ring
      have h0' :
          (∫ z : ℝ, Real.exp ((lambda * L ^ 2 / 2) * z ^ 2) ∂μStd) =
            1 / Real.sqrt (1 - lambda * L ^ 2) := by
        simpa [h1, Real.exp_zero, zero_mul, add_comm, add_left_comm, add_assoc] using h0
      have h0'' :
          (∫ z : ℝ, Real.exp (z ^ 2 * (lambda * L ^ 2 / 2)) ∂μStd) =
            1 / Real.sqrt (1 - lambda * L ^ 2) := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using h0'
      calc
        (∫ z : ℝ, (2 : ℝ) * Real.exp ((lambda * L ^ 2 / 2) * z ^ 2) ∂μStd)
            = (2 : ℝ) * ∫ z : ℝ, Real.exp (z ^ 2 * (lambda * L ^ 2 / 2)) ∂μStd := by
                have hswap :
                    (∫ z : ℝ, (2 : ℝ) * Real.exp ((lambda * L ^ 2 / 2) * z ^ 2) ∂μStd) =
                      ∫ z : ℝ, (2 : ℝ) * Real.exp (z ^ 2 * (lambda * L ^ 2 / 2)) ∂μStd := by
                  refine MeasureTheory.integral_congr_ae ?_
                  exact ae_of_all _ (fun z => by simp only [mul_comm])
                have hconst :
                    (∫ z : ℝ, (2 : ℝ) * Real.exp (z ^ 2 * (lambda * L ^ 2 / 2)) ∂μStd) =
                      (2 : ℝ) * ∫ z : ℝ, Real.exp (z ^ 2 * (lambda * L ^ 2 / 2)) ∂μStd := by
                  simpa [mul_assoc] using
                    (MeasureTheory.integral_const_mul (μ := μStd) (2 : ℝ)
                      (fun z : ℝ => Real.exp (z ^ 2 * (lambda * L ^ 2 / 2))))
                simpa [hswap] using hconst
        _ = 2 * (1 / Real.sqrt (1 - lambda * L ^ 2)) := by simp [h0'']
    refine (MeasureTheory.Integrable.of_integral_ne_zero (μ := μStd) ?_)
    have hpos : 0 < (2 : ℝ) * (1 / Real.sqrt (1 - lambda * L ^ 2)) := by
      have : 0 < 1 - lambda * L ^ 2 := by nlinarith
      have hsqrt : 0 < Real.sqrt (1 - lambda * L ^ 2) := Real.sqrt_pos.2 this
      exact mul_pos (by norm_num) (div_pos (by norm_num) hsqrt)
    exact ne_of_gt (by simpa [hval] using hpos)

  -- Define the curried integrand for the Gaussian mixture.
  let f : α → ℝ → ℝ := fun x z => Real.exp ((Real.sqrt lambda * X x) * z)
  have hf_meas : Measurable (Function.uncurry f) := by
    have hX : Measurable fun p : α × ℝ => X p.1 := hX_meas.comp measurable_fst
    have hmul : Measurable fun p : α × ℝ => (Real.sqrt lambda * X p.1) * p.2 := by
      fun_prop
    change Measurable (Real.exp ∘ fun p : α × ℝ => (Real.sqrt lambda * X p.1) * p.2)
    exact Real.measurable_exp.comp hmul

  have hf_slice_int : ∀ z : ℝ, Integrable (fun x => f x z) μ := by
    intro z
    have : (fun x => f x z) = fun x => Real.exp ((Real.sqrt lambda * z) * X x) := by
      funext x
      simp [f, mul_left_comm, mul_comm]
    simpa [this, mul_assoc] using hX_int (Real.sqrt lambda * z)

  have hmgf_bound : ∀ z : ℝ,
      (∫ x, f x z ∂μ) ≤ 2 * Real.exp ((lambda * L ^ 2 / 2) * z ^ 2) := by
    intro z
    set t : ℝ := Real.sqrt lambda * z with ht_def
    have ht_sq : t ^ 2 = lambda * z ^ 2 := by
      have ht' : t = z * Real.sqrt lambda := by
        simp [t, mul_comm]
      rw [ht']
      have hmul : (z * Real.sqrt lambda) ^ 2 = z ^ 2 * (Real.sqrt lambda) ^ 2 := by
        simp [pow_two, mul_assoc, mul_left_comm, mul_comm]
      simp [hmul, Real.sq_sqrt hlambda0.le, mul_comm]
    have hf_rewrite : (∫ x, f x z ∂μ) = ∫ x, Real.exp (t * X x) ∂μ := by
      simp [f, t, mul_left_comm, mul_comm]
    by_cases ht_nonneg : 0 ≤ t
    · have hbound :=
        mgf_bound_of_tail (μ := μ) (X := X) (L := L) hL hX_meas h_tail t ht_nonneg (by
          simpa [t] using hX_int t)
      have hbound' : (∫ x, f x z ∂μ) ≤ 2 * Real.exp (L ^ 2 * t ^ 2 / 2) := by
        calc
          (∫ x, f x z ∂μ) = ∫ x, Real.exp (t * X x) ∂μ := hf_rewrite
          _ ≤ 2 * Real.exp (L ^ 2 * t ^ 2 / 2) := hbound
      have hrhs : L ^ 2 * t ^ 2 / 2 = (lambda * L ^ 2 / 2) * z ^ 2 := by
        simp [ht_sq, mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv]
      have hrhs_exp : Real.exp (L ^ 2 * t ^ 2 / 2) = Real.exp ((lambda * L ^ 2 / 2) * z ^ 2) := by
        simp [hrhs]
      simpa [hrhs_exp] using hbound'
    · have ht_pos : 0 ≤ -t := by linarith
      have hbound :=
        mgf_bound_of_tail (μ := μ) (X := fun x => -X x) (L := L) hL
          (hX_meas.neg) h_tail_neg (-t) ht_pos (by
            simpa [mul_assoc] using hX_int t)
      have hbound' : (∫ x, f x z ∂μ) ≤ 2 * Real.exp (L ^ 2 * (-t) ^ 2 / 2) := by
        calc
          (∫ x, f x z ∂μ) = ∫ x, Real.exp ((-t) * (-X x)) ∂μ := by
              simp [f, t, mul_left_comm, mul_comm]
          _ ≤ 2 * Real.exp (L ^ 2 * (-t) ^ 2 / 2) := hbound
      have hbound'' : (∫ x, f x z ∂μ) ≤ 2 * Real.exp (L ^ 2 * t ^ 2 / 2) := by
        simpa [pow_two] using hbound'
      have hrhs : L ^ 2 * t ^ 2 / 2 = (lambda * L ^ 2 / 2) * z ^ 2 := by
        simp [ht_sq, mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv]
      simpa [hrhs] using hbound''

  -- Show `uncurry f` is integrable on the product measure so we can use Fubini.
  have hf_prod_int : Integrable (Function.uncurry f) (μ.prod μStd) := by
    have hf_aesm : AEStronglyMeasurable (Function.uncurry f) (μ.prod μStd) :=
      hf_meas.aestronglyMeasurable
    have h1 : ∀ᵐ z ∂μStd, Integrable (fun x => f x z) μ := by
      exact ae_of_all _ hf_slice_int
    have h2 : Integrable (fun z => ∫ x, ‖f x z‖ ∂μ) μStd := by
      -- dominate the integral by an integrable Gaussian function
      have hnonneg : ∀ z, 0 ≤ ∫ x, ‖f x z‖ ∂μ := by
        intro z
        have hnn : 0 ≤ᵐ[μ] fun x => ‖f x z‖ := by
          refine ae_of_all _ (fun _ => ?_)
          simp [f, Real.exp_nonneg]
        exact integral_nonneg_of_ae hnn
      have hdom :
          ∀ᵐ z ∂μStd, ‖(∫ x, ‖f x z‖ ∂μ)‖ ≤ 2 * Real.exp ((lambda * L ^ 2 / 2) * z ^ 2) := by
        refine ae_of_all _ (fun z => ?_)
        have hz :
            (∫ x, |f x z| ∂μ) ≤ 2 * Real.exp ((lambda * L ^ 2 / 2) * z ^ 2) := by
          have hnn_f : 0 ≤ᵐ[μ] fun x => f x z := ae_of_all _ (fun _ => by simp [f, Real.exp_nonneg])
          have habs : (fun x => |f x z|) =ᵐ[μ] fun x => f x z := by
            filter_upwards [hnn_f] with x hx
            simp [abs_of_nonneg hx]
          have hint : (∫ x, |f x z| ∂μ) = ∫ x, f x z ∂μ :=
            (integral_congr_ae habs)
          simpa [hint] using hmgf_bound z
        have hn : 0 ≤ ∫ x, |f x z| ∂μ := by
          have hnn_abs : 0 ≤ᵐ[μ] fun x => |f x z| := ae_of_all _ (fun _ => abs_nonneg _)
          exact integral_nonneg_of_ae hnn_abs
        have hzabs : |∫ x, |f x z| ∂μ| ≤ 2 * Real.exp ((lambda * L ^ 2 / 2) * z ^ 2) := by
          simpa [abs_of_nonneg hn] using hz
        simpa [Real.norm_eq_abs] using hzabs
      have hmeas : AEStronglyMeasurable (fun z => ∫ x, ‖f x z‖ ∂μ) μStd := by
        have : SFinite μ := (inferInstance : SFinite μ)
        have hmeas_unc : Measurable (Function.uncurry fun x z => ‖f x z‖) := by
          change Measurable (Norm.norm ∘ Function.uncurry f)
          exact measurable_norm.comp hf_meas
        have hstrong : StronglyMeasurable (Function.uncurry fun x z => ‖f x z‖) :=
          hmeas_unc.stronglyMeasurable
        exact (MeasureTheory.StronglyMeasurable.integral_prod_left (μ := μ)
          (f := fun x z => ‖f x z‖) hstrong).aestronglyMeasurable
      exact Integrable.mono' hμStd_int hmeas hdom
    have : SFinite μ := (inferInstance : SFinite μ)
    exact (integrable_prod_iff' (μ := μ) (ν := μStd) hf_aesm).2 ⟨h1, h2⟩

  -- Gaussian mixture identity, pointwise in `x`.
  have hmix : ∀ x,
      (∫ z : ℝ, f x z ∂μStd) = Real.exp (lambda * (X x) ^ 2 / 2) := by
    intro x
    have hmgf := std_gaussian_mgf (L := X x) (t := Real.sqrt lambda)
    simpa [f, pow_two, mul_assoc, mul_left_comm, mul_comm, Real.sq_sqrt hlambda0.le] using hmgf

  -- Use Fubini to swap integrals and apply the MGF bound under the outer Gaussian integral.
  have hint1 :
      (∫ x, Real.exp (lambda * (X x) ^ 2 / 2) ∂μ) =
        ∫ x, ∫ z, f x z ∂μStd ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_of_all _ hmix] with x hx
    symm
    exact hx

  have hint2 :
      (∫ x, ∫ z, f x z ∂μStd ∂μ) = ∫ z, ∫ x, f x z ∂μ ∂μStd := by
    simpa [Function.uncurry] using (integral_integral_swap (μ := μ) (ν := μStd) (f := f)
      hf_prod_int)

  have hbound :
      (∫ z, ∫ x, f x z ∂μ ∂μStd) ≤ ∫ z, 2 * Real.exp ((lambda * L ^ 2 / 2) * z ^ 2) ∂μStd := by
    refine integral_mono_of_nonneg ?_ hμStd_int ?_
    · refine ae_of_all _ (fun z => ?_)
      have : 0 ≤ ∫ x, f x z ∂μ := by
        have hnn : 0 ≤ᵐ[μ] fun x => f x z := ae_of_all _ (fun _ => by simp [f, Real.exp_nonneg])
        exact integral_nonneg_of_ae hnn
      exact this
    · refine ae_of_all _ (fun z => ?_)
      exact hmgf_bound z

  -- Evaluate the outer Gaussian integral using the explicit formula.
  have houter :
      (∫ z : ℝ, 2 * Real.exp ((lambda * L ^ 2 / 2) * z ^ 2) ∂μStd) =
        2 / Real.sqrt (1 - lambda * L ^ 2) := by
    have h0 :=
      gaussianReal_integral_exp_linear_add_quadratic (a := (0 : ℝ)) (b := lambda * L ^ 2 / 2) hb'
    have h1 : 1 - 2 * (lambda * L ^ 2 / 2) = 1 - lambda * L ^ 2 := by ring
    have h0' :
        (∫ z : ℝ, Real.exp ((lambda * L ^ 2 / 2) * z ^ 2) ∂μStd) =
          1 / Real.sqrt (1 - lambda * L ^ 2) := by
      simpa [h1, Real.exp_zero, zero_mul, add_comm, add_left_comm, add_assoc] using h0
    calc
      (∫ z : ℝ, 2 * Real.exp ((lambda * L ^ 2 / 2) * z ^ 2) ∂μStd)
          = (2 : ℝ) * ∫ z : ℝ, Real.exp ((lambda * L ^ 2 / 2) * z ^ 2) ∂μStd := by
              simpa [two_mul] using (integral_const_mul (μ := μStd) (r := (2 : ℝ))
                (f := fun z : ℝ => Real.exp ((lambda * L ^ 2 / 2) * z ^ 2)))
      _ = (2 : ℝ) * (1 / Real.sqrt (1 - lambda * L ^ 2)) := by
              rw [h0']
      _ = 2 / Real.sqrt (1 - lambda * L ^ 2) := by
              simp [div_eq_mul_inv]

  have hint3 :
      (∫ x, Real.exp (lambda * (X x) ^ 2 / 2) ∂μ) ≤ 2 / Real.sqrt (1 - lambda * L ^ 2) := by
    have h1' :
        (∫ x, Real.exp (lambda * (X x) ^ 2 / 2) ∂μ) ≤
          ∫ z : ℝ, 2 * Real.exp ((lambda * L ^ 2 / 2) * z ^ 2) ∂μStd := by
      simpa [hint1, hint2] using hbound
    have h2' :
        (∫ z : ℝ, 2 * Real.exp ((lambda * L ^ 2 / 2) * z ^ 2) ∂μStd) ≤
          2 / Real.sqrt (1 - lambda * L ^ 2) := by
      simp [houter]
    exact le_trans h1' h2'

  -- Integrability follows from the existence of the integral computed via Fubini.
  have hint_int :
      Integrable (fun x => Real.exp (lambda * (X x) ^ 2 / 2)) μ := by
    have h_int2 : Integrable (fun x => ∫ z, f x z ∂μStd) μ :=
      hf_prod_int.integral_prod_left
    refine h_int2.congr ?_
    refine ae_of_all _ (fun x => ?_)
    simpa using (hmix x)

  exact ⟨hint_int, hint3⟩

/-- Exp-square moment with a shift: under the hypotheses of `subgaussian_exp_sq_integrable`, for
any `M` and `0 ≤ λ` with `λ L² < 1`, `exp(λ (X + M)² / 2)` is integrable and
`E[exp(λ (X + M)² / 2)] ≤ 2 / √(1 - λ L²) · exp(λ M² / (2 (1 - λ L²)))`. Applied with `X = v - M`
for a median `M` of `v`, this is the bound of Lemma 4.4. -/
lemma subgaussian_exp_sq_moment_with_median {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (X : α → ℝ) (L : ℝ) (hL : 0 < L) (M : ℝ)
    (hX_meas : Measurable X)
    (h_tail : ∀ s : ℝ, 0 < s → μ {x | X x ≥ L * s} ≤ ENNReal.ofReal (1 - stdNormalCDF s))
    (h_tail_neg : ∀ s : ℝ, 0 < s → μ {x | -X x ≥ L * s} ≤ ENNReal.ofReal (1 - stdNormalCDF s))
    (hX_int : ∀ t : ℝ, Integrable (fun x => Real.exp (t * X x)) μ)
    (lambda : ℝ) (hlambda0 : 0 ≤ lambda) (hlambda : lambda * L ^ 2 < 1) :
    Integrable (fun x => Real.exp (lambda * (X x + M) ^ 2 / 2)) μ ∧
    ∫ x, Real.exp (lambda * (X x + M) ^ 2 / 2) ∂μ ≤
      (2 / Real.sqrt (1 - lambda * L ^ 2)) *
        Real.exp (lambda * M ^ 2 / (2 * (1 - lambda * L ^ 2))) := by
  -- case `λ = 0`
  by_cases hlam0 : lambda = 0
  · subst hlam0
    simp only [zero_mul, zero_div, Real.exp_zero, sub_zero, Real.sqrt_one, div_one]
    constructor
    · exact integrable_const 1
    · simp only [integral_const, smul_eq_mul, mul_one]
      norm_num
  have hlam_pos : 0 < lambda := lt_of_le_of_ne hlambda0 (Ne.symm hlam0)
  classical
  let μStd : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  have : IsProbabilityMeasure μStd := by infer_instance

  have hb' : lambda * L ^ 2 / 2 < 1 / 2 := by linarith

  set a : ℝ := Real.sqrt lambda * M with ha_def
  set b : ℝ := lambda * L ^ 2 / 2 with hb_def
  have hb : b < 1 / 2 := by simpa [hb_def] using hb'

  have hdom_int :
      Integrable (fun z : ℝ => (2 : ℝ) * Real.exp (a * z + b * z ^ 2)) μStd := by
    have h0 := gaussianReal_integral_exp_linear_add_quadratic a b hb
    refine Integrable.of_integral_ne_zero (μ := μStd) ?_
    have hden : 0 < 1 - 2 * b := by linarith [hb]
    have hsqrt : 0 < Real.sqrt (1 - 2 * b) := Real.sqrt_pos.2 hden
    have hfront : 0 < (1 / Real.sqrt (1 - 2 * b)) := div_pos (by norm_num) hsqrt
    have hpos :
        0 < (2 : ℝ) * ((1 / Real.sqrt (1 - 2 * b)) *
          Real.exp (a ^ 2 / (2 * (1 - 2 * b)))) := by
      exact mul_pos (by norm_num) (mul_pos hfront (Real.exp_pos _))
    have hcalc :
        (∫ z : ℝ, (2 : ℝ) * Real.exp (a * z + b * z ^ 2) ∂μStd) =
          (2 : ℝ) * ((1 / Real.sqrt (1 - 2 * b)) *
            Real.exp (a ^ 2 / (2 * (1 - 2 * b)))) := by
      calc
        (∫ z : ℝ, (2 : ℝ) * Real.exp (a * z + b * z ^ 2) ∂μStd)
            = (2 : ℝ) * ∫ z : ℝ, Real.exp (a * z + b * z ^ 2) ∂μStd := by
                simpa using
                  (integral_const_mul (μ := μStd) (r := (2 : ℝ))
                    (f := fun z : ℝ => Real.exp (a * z + b * z ^ 2)))
        _ = (2 : ℝ) * ((1 / Real.sqrt (1 - 2 * b)) *
              Real.exp (a ^ 2 / (2 * (1 - 2 * b)))) := by
                rw [h0]
    exact ne_of_gt (by simpa [hcalc] using hpos)

  -- Define the curried integrand for the Gaussian mixture.
  let f : α → ℝ → ℝ := fun x z => Real.exp ((Real.sqrt lambda * (X x + M)) * z)
  have hf_meas : Measurable (Function.uncurry f) := by
    have hX : Measurable fun p : α × ℝ => X p.1 := hX_meas.comp measurable_fst
    have hmul : Measurable fun p : α × ℝ => (Real.sqrt lambda * (X p.1 + M)) * p.2 := by
      fun_prop
    change Measurable (Real.exp ∘ fun p : α × ℝ => (Real.sqrt lambda * (X p.1 + M)) * p.2)
    exact Real.measurable_exp.comp hmul

  have hf_slice_int : ∀ z : ℝ, Integrable (fun x => f x z) μ := by
    intro z
    have : (fun x => f x z) =
        fun x => Real.exp ((Real.sqrt lambda * z) * X x) * Real.exp ((Real.sqrt lambda * z) * M) := by
      funext x
      simp [f, add_mul, mul_add, mul_left_comm, mul_comm, Real.exp_add]
    have hbase : Integrable (fun x => Real.exp ((Real.sqrt lambda * z) * X x)) μ :=
      by simpa using hX_int (Real.sqrt lambda * z)
    simpa [this] using hbase.mul_const (Real.exp ((Real.sqrt lambda * z) * M))

  have hmgf_bound : ∀ z : ℝ,
      (∫ x, f x z ∂μ) ≤ 2 * Real.exp (a * z + b * z ^ 2) := by
    intro z
    set t : ℝ := Real.sqrt lambda * z with ht_def
    have ht_sq : t ^ 2 = lambda * z ^ 2 := by
      have ht' : t = z * Real.sqrt lambda := by
        simp [t, mul_comm]
      rw [ht']
      have hmul : (z * Real.sqrt lambda) ^ 2 = z ^ 2 * (Real.sqrt lambda) ^ 2 := by
        simp [pow_two, mul_assoc, mul_left_comm, mul_comm]
      simp [hmul, Real.sq_sqrt hlambda0, mul_comm]
    have hsplit :
        (∫ x, f x z ∂μ) = Real.exp (a * z) *
          (∫ x, Real.exp (t * X x) ∂μ) := by
      have : (fun x => f x z) = fun x => Real.exp ((Real.sqrt lambda * M) * z) * Real.exp (t * X x) := by
        funext x
        simp [f, t, add_mul, mul_add, mul_left_comm, mul_comm, Real.exp_add]
      have hconst :
          (∫ x : α, Real.exp ((Real.sqrt lambda * M) * z) * Real.exp (t * X x) ∂μ) =
            Real.exp ((Real.sqrt lambda * M) * z) * ∫ x : α, Real.exp (t * X x) ∂μ := by
        simpa [mul_assoc] using
          (MeasureTheory.integral_const_mul (μ := μ) (Real.exp ((Real.sqrt lambda * M) * z))
            (fun x : α => Real.exp (t * X x)))
      calc
        (∫ x, f x z ∂μ)
            = ∫ x : α, Real.exp ((Real.sqrt lambda * M) * z) * Real.exp (t * X x) ∂μ := by
                simp only [this]
        _ = Real.exp ((Real.sqrt lambda * M) * z) * ∫ x : α, Real.exp (t * X x) ∂μ := hconst
        _ = Real.exp (a * z) * ∫ x : α, Real.exp (t * X x) ∂μ := by
              simp only [mul_comm, mul_left_comm, a]
    -- bound the MGF term depending on the sign of t
    have hmgf_term :
        (∫ x, Real.exp (t * X x) ∂μ) ≤ 2 * Real.exp (L ^ 2 * t ^ 2 / 2) := by
      by_cases ht_nonneg : 0 ≤ t
      · exact mgf_bound_of_tail (μ := μ) (X := X) (L := L) hL hX_meas h_tail t ht_nonneg (hX_int t)
      · have ht_pos : 0 ≤ -t := by linarith
        -- case `t < 0`: apply the bound for positive `t` to `-X`
        have h' :=
          mgf_bound_of_tail (μ := μ) (X := fun x => -X x) (L := L) hL
            (hX_meas.neg) h_tail_neg (-t) ht_pos (by
              simpa [mul_assoc] using hX_int t)
        simpa [mul_assoc, mul_left_comm, mul_comm] using h'
    have hmgf_term' :
        (∫ x, Real.exp (t * X x) ∂μ) ≤ 2 * Real.exp (b * z ^ 2) := by
      have : Real.exp (L ^ 2 * t ^ 2 / 2) = Real.exp ((lambda * L ^ 2 / 2) * z ^ 2) := by
        simp [ht_sq, mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv]
      simpa [hb_def, this] using hmgf_term
    have hzpos : 0 ≤ Real.exp (a * z) := by exact Real.exp_nonneg _
    have hzmul :
        Real.exp (a * z) * (2 * Real.exp (b * z ^ 2)) =
          2 * Real.exp (a * z + b * z ^ 2) := by
      ring_nf
      simp [Real.exp_add, mul_comm]
    calc
      (∫ x, f x z ∂μ)
          = Real.exp (a * z) * (∫ x, Real.exp (t * X x) ∂μ) := by
              simp [hsplit]
      _ ≤ Real.exp (a * z) * (2 * Real.exp (b * z ^ 2)) := by
              exact mul_le_mul_of_nonneg_left hmgf_term' hzpos
      _ = 2 * Real.exp (a * z + b * z ^ 2) := hzmul

  -- Show `uncurry f` is integrable on the product measure so we can use Fubini.
  have hf_prod_int : Integrable (Function.uncurry f) (μ.prod μStd) := by
    have hf_aesm : AEStronglyMeasurable (Function.uncurry f) (μ.prod μStd) :=
      hf_meas.aestronglyMeasurable
    have h1 : ∀ᵐ z ∂μStd, Integrable (fun x => f x z) μ := by
      exact ae_of_all _ hf_slice_int
    -- dominate `z ↦ ∫ ‖f x z‖` using an integrable Gaussian function with linear+quadratic exponent
    have h2 : Integrable (fun z => ∫ x, ‖f x z‖ ∂μ) μStd := by
      have hmeas : AEStronglyMeasurable (fun z => ∫ x, ‖f x z‖ ∂μ) μStd := by
        have : SFinite μ := (inferInstance : SFinite μ)
        have hmeas_unc : Measurable (Function.uncurry fun x z => ‖f x z‖) := by
          change Measurable (Norm.norm ∘ Function.uncurry f)
          exact measurable_norm.comp hf_meas
        have hstrong : StronglyMeasurable (Function.uncurry fun x z => ‖f x z‖) :=
          hmeas_unc.stronglyMeasurable
        exact (MeasureTheory.StronglyMeasurable.integral_prod_left (μ := μ)
          (f := fun x z => ‖f x z‖) hstrong).aestronglyMeasurable
      have hdom :
          ∀ᵐ z ∂μStd, ‖(∫ x, ‖f x z‖ ∂μ)‖ ≤ (2 : ℝ) * Real.exp (a * z + b * z ^ 2) := by
        refine ae_of_all _ (fun z => ?_)
        have hnn_abs : 0 ≤ ∫ x, |f x z| ∂μ := by
          have hnn' : 0 ≤ᵐ[μ] fun x => |f x z| := by
            refine ae_of_all _ (fun _ => abs_nonneg _)
          exact integral_nonneg_of_ae hnn'
        have hz_abs :
            (∫ x, |f x z| ∂μ) ≤ (2 : ℝ) * Real.exp (a * z + b * z ^ 2) := by
          have hnn_f : 0 ≤ᵐ[μ] fun x => f x z := ae_of_all _ (fun _ => by simp [f, Real.exp_nonneg])
          have habs : (fun x => |f x z|) =ᵐ[μ] fun x => f x z := by
            filter_upwards [hnn_f] with x hx
            simp [abs_of_nonneg hx]
          have hint : (∫ x, |f x z| ∂μ) = ∫ x, f x z ∂μ := integral_congr_ae habs
          simpa [hint] using hmgf_bound z
        have hzabs : |∫ x, |f x z| ∂μ| ≤ (2 : ℝ) * Real.exp (a * z + b * z ^ 2) := by
          simpa [abs_of_nonneg hnn_abs] using hz_abs
        simpa [Real.norm_eq_abs] using hzabs
      exact Integrable.mono' hdom_int hmeas hdom
    have : SFinite μ := (inferInstance : SFinite μ)
    exact (integrable_prod_iff' (μ := μ) (ν := μStd) hf_aesm).2 ⟨h1, h2⟩

  -- Gaussian mixture identity, pointwise in `x`.
  have hmix : ∀ x,
      (∫ z : ℝ, f x z ∂μStd) = Real.exp (lambda * (X x + M) ^ 2 / 2) := by
    intro x
    have hmgf := std_gaussian_mgf (L := (X x + M)) (t := Real.sqrt lambda)
    simpa [f, pow_two, mul_assoc, mul_left_comm, mul_comm, Real.sq_sqrt hlam_pos.le] using hmgf

  -- Main bound via Fubini and explicit Gaussian integration.
  have hint_eq :
      (∫ x, Real.exp (lambda * (X x + M) ^ 2 / 2) ∂μ) =
        ∫ x, ∫ z, f x z ∂μStd ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_of_all _ hmix] with x hx
    symm
    exact hx

  have hint_swap :
      (∫ x, ∫ z, f x z ∂μStd ∂μ) = ∫ z, ∫ x, f x z ∂μ ∂μStd := by
    simpa [Function.uncurry] using (integral_integral_swap (μ := μ) (ν := μStd) (f := f)
      hf_prod_int)

  have hbound :
      (∫ z, ∫ x, f x z ∂μ ∂μStd) ≤
        ∫ z, (2 : ℝ) * Real.exp (a * z + b * z ^ 2) ∂μStd := by
    refine integral_mono_of_nonneg ?_ hdom_int ?_
    · refine ae_of_all _ (fun z => ?_)
      have hnn : 0 ≤ᵐ[μ] fun x => f x z := ae_of_all _ (fun _ => by simp [f, Real.exp_nonneg])
      exact integral_nonneg_of_ae hnn
    · exact ae_of_all _ hmgf_bound

  -- Evaluate the outer integral explicitly.
  have houter :
      (∫ z : ℝ,
          (2 : ℝ) * Real.exp (a * z + b * z ^ 2)
          ∂μStd) =
        (2 / Real.sqrt (1 - lambda * L ^ 2)) *
          Real.exp (lambda * M ^ 2 / (2 * (1 - lambda * L ^ 2))) := by
    have h0 := gaussianReal_integral_exp_linear_add_quadratic a b hb
    have h1 : 1 - 2 * b = 1 - lambda * L ^ 2 := by
      simp [hb_def]
      ring
    have h2 : a ^ 2 = lambda * M ^ 2 := by
      calc
        a ^ 2 = (Real.sqrt lambda * M) ^ 2 := by simp [ha_def]
        _ = (Real.sqrt lambda) ^ 2 * M ^ 2 := by
              simp [pow_two, mul_assoc, mul_left_comm, mul_comm]
        _ = lambda * M ^ 2 := by
              simp [Real.sq_sqrt hlambda0]
    calc
      (∫ z : ℝ, (2 : ℝ) * Real.exp (a * z + b * z ^ 2) ∂μStd)
          = (2 : ℝ) * ∫ z : ℝ, Real.exp (a * z + b * z ^ 2) ∂μStd := by
              simpa using
                (integral_const_mul (μ := μStd) (r := (2 : ℝ))
                  (f := fun z : ℝ => Real.exp (a * z + b * z ^ 2)))
      _ = (2 : ℝ) * ((1 / Real.sqrt (1 - 2 * b)) *
            Real.exp (a ^ 2 / (2 * (1 - 2 * b)))) := by
              rw [h0]
      _ = (2 / Real.sqrt (1 - lambda * L ^ 2)) *
            Real.exp (lambda * M ^ 2 / (2 * (1 - lambda * L ^ 2))) := by
              simp [div_eq_mul_inv, h1, h2, mul_assoc, mul_left_comm, mul_comm]

  have hint_bound :
      (∫ x, Real.exp (lambda * (X x + M) ^ 2 / 2) ∂μ) ≤
        (2 / Real.sqrt (1 - lambda * L ^ 2)) *
          Real.exp (lambda * M ^ 2 / (2 * (1 - lambda * L ^ 2))) := by
    calc
      (∫ x, Real.exp (lambda * (X x + M) ^ 2 / 2) ∂μ)
          = ∫ z, ∫ x, f x z ∂μ ∂μStd := by
              simp [hint_eq, hint_swap]
      _ ≤ ∫ z, (2 : ℝ) * Real.exp (a * z + b * z ^ 2) ∂μStd :=
              hbound
      _ = (2 / Real.sqrt (1 - lambda * L ^ 2)) *
            Real.exp (lambda * M ^ 2 / (2 * (1 - lambda * L ^ 2))) := houter

  have hint_int :
      Integrable (fun x => Real.exp (lambda * (X x + M) ^ 2 / 2)) μ := by
    have h_int2 : Integrable (fun x => ∫ z, f x z ∂μStd) μ :=
      hf_prod_int.integral_prod_left
    refine h_int2.congr ?_
    refine ae_of_all _ (fun x => ?_)
    simpa using (hmix x)

  exact ⟨hint_int, hint_bound⟩

/-! ### Exponential integrability for Lipschitz functions under product Gaussians -/

/-- If `v` is `L`-Lipschitz on `Fin n → ℝ` (sup norm), then `exp(t v)` is integrable under the
standard Gaussian product measure for every `t`. -/
lemma integrable_exp_mul_of_lipschitz_pi_gaussian {n : ℕ}
    (v : (Fin n → ℝ) → ℝ) (L : ℝ) (hL0 : 0 ≤ L) (hv_lip : LipschitzWith ⟨L, hL0⟩ v) (t : ℝ) :
    Integrable (fun x => Real.exp (t * v x))
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
  classical
  let μn : Measure (Fin n → ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  let x0 : Fin n → ℝ := 0
  -- Lipschitz gives linear growth: |v x| ≤ |v x0| + L * ‖x‖.
  have hv_growth : ∀ x, |v x| ≤ |v x0| + L * ‖x‖ := by
    intro x
    have hsub : |v x - v x0| ≤ L * dist x x0 := hv_lip.norm_sub_le x x0
    have habs : |v x| ≤ |v x - v x0| + |v x0| := by
      have hx : (v x - v x0) + v x0 = v x := by ring
      simpa [Real.norm_eq_abs, hx] using (norm_add_le (v x - v x0) (v x0))
    have hdist : dist x x0 = ‖x‖ := by
      simp only [dist_eq_norm, sub_zero, x0]
    calc
      |v x| ≤ |v x - v x0| + |v x0| := habs
      _ ≤ L * dist x x0 + |v x0| := by linarith [hsub]
      _ = |v x0| + L * ‖x‖ := by simp [hdist, add_comm]
  -- Bound `‖x‖` by the sum of coordinate norms.
  have hnorm_le_sum : ∀ x : Fin n → ℝ, ‖x‖ ≤ ∑ i : Fin n, |x i| := by
    intro x
    classical
    have hsup_le_sum_nn :
        (Finset.univ.sup fun i : Fin n => ‖x i‖₊) ≤ ∑ i : Fin n, ‖x i‖₊ := by
      refine Finset.sup_le_iff.2 ?_
      intro i hi
      have hnn : ∀ j : Fin n, 0 ≤ ‖x j‖₊ := fun _ => by simp
      simpa using (Finset.single_le_sum (fun j _ => hnn j) (by simp))
    have hnorm_def : ‖x‖ = (↑(Finset.univ.sup fun i : Fin n => ‖x i‖₊) : ℝ) := by
      simpa using (Pi.norm_def x)
    have hsum_eq : (∑ i : Fin n, (‖x i‖₊ : ℝ)) = ∑ i : Fin n, |x i| := by simp
    have : (↑(Finset.univ.sup fun i : Fin n => ‖x i‖₊) : ℝ) ≤ ∑ i : Fin n, |x i| := by
      have := (NNReal.coe_le_coe).2 hsup_le_sum_nn
      simpa [hsum_eq] using this
    simpa [hnorm_def] using this
  -- Dominate `exp(t * v x)` by a product of integrable coordinate functions.
  set c : ℝ := |t| * L with hc_def
  have hcoord_int :
      ∀ i : Fin n, Integrable (fun z : ℝ => Real.exp (c * |z|)) (ProbabilityTheory.gaussianReal 0 1) := by
    intro _i
    simpa [c] using integrable_exp_mul_abs_gaussianReal c
  have hprod_int :
      Integrable (fun x : Fin n → ℝ => ∏ i : Fin n, Real.exp (c * |x i|)) μn := by
    simpa [μn] using (MeasureTheory.Integrable.fintype_prod (ι := Fin n)
      (μ := fun _ : Fin n => (ProbabilityTheory.gaussianReal 0 1))
      (f := fun _i => fun z : ℝ => Real.exp (c * |z|)) hcoord_int)
  let dom : (Fin n → ℝ) → ℝ := fun x =>
    Real.exp (|t| * |v x0|) * ∏ i : Fin n, Real.exp (c * |x i|)
  have hdom_int : Integrable dom μn := (hprod_int.const_mul (Real.exp (|t| * |v x0|)))
  have hbound : ∀ x, Real.exp (t * v x) ≤ dom x := by
    intro x
    have htv : t * v x ≤ |t| * |v x| := by
      have : t * v x ≤ |t * v x| := le_abs_self _
      simpa [abs_mul] using this
    have hvx : |v x| ≤ |v x0| + L * ‖x‖ := hv_growth x
    have hmul : |t| * |v x| ≤ |t| * (|v x0| + L * ‖x‖) :=
      mul_le_mul_of_nonneg_left hvx (abs_nonneg t)
    have hsum_norm : |t| * (|v x0| + L * ‖x‖) ≤ |t| * |v x0| + c * (∑ i : Fin n, |x i|) := by
      have hA : |t| * (|v x0| + L * ‖x‖) = |t| * |v x0| + |t| * (L * ‖x‖) := by ring
      rw [hA]
      have hc_nonneg : 0 ≤ c := mul_nonneg (abs_nonneg t) hL0
      have hlin : |t| * (L * ‖x‖) ≤ c * (∑ i : Fin n, |x i|) := by
        have : |t| * (L * ‖x‖) = c * ‖x‖ := by simp [c, mul_assoc, mul_left_comm, mul_comm]
        rw [this]
        exact mul_le_mul_of_nonneg_left (hnorm_le_sum x) hc_nonneg
      have := add_le_add_left hlin (|t| * |v x0|)
      simpa [add_assoc, add_left_comm, add_comm] using this
    have h_exp :
        Real.exp (t * v x) ≤ Real.exp (|t| * |v x0| + c * (∑ i : Fin n, |x i|)) :=
      Real.exp_le_exp.mpr (htv.trans (hmul.trans hsum_norm))
    have hmul' :
        Real.exp (|t| * |v x0| + c * (∑ i : Fin n, |x i|)) =
          Real.exp (|t| * |v x0|) * (∏ i : Fin n, Real.exp (c * |x i|)) := by
      classical
      have hsum :
          c * (∑ i : Fin n, |x i|) = ∑ i : Fin n, |x i| * c := by
        simp [Finset.mul_sum, mul_comm]
      have hexp_sum :
          Real.exp (∑ i : Fin n, |x i| * c) = ∏ i : Fin n, Real.exp (|x i| * c) := by
        simpa using (Real.exp_sum (Finset.univ) (fun i : Fin n => |x i| * c))
      simp [Real.exp_add, hsum, hexp_sum, mul_comm]
    simpa [dom, hmul'] using h_exp

  have hfinal : Integrable (fun x => Real.exp (t * v x)) μn := by
    have hdom : ∀ᵐ x ∂μn, ‖Real.exp (t * v x)‖ ≤ dom x := by
      refine ae_of_all _ (fun x => ?_)
      simpa [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)] using hbound x
    have hf_meas : AEStronglyMeasurable (fun x => Real.exp (t * v x)) μn := by
      have hv_meas : Measurable v := hv_lip.continuous.measurable
      have hmul : Measurable fun x : Fin n → ℝ => t * v x := by
        fun_prop
      change AEStronglyMeasurable (Real.exp ∘ fun x : Fin n → ℝ => t * v x) μn
      exact (Real.measurable_exp.comp hmul).aestronglyMeasurable
    exact Integrable.mono' hdom_int hf_meas hdom
  simpa [μn] using hfinal

end LipschitzExpSq

open LipschitzExpSq

/-! ### Main theorem -/

/-- Lemma 4.4 of Mossel–Neeman (with a Lipschitz constant `L`). Let `v : ℝⁿ → ℝ` be `L`-Lipschitz
for the sup norm on `Fin n → ℝ`, with median `M` under the standard Gaussian (both `{v ≤ M}` and
`{v ≥ M}` have measure at least `1/2`), and let `0 ≤ λ` with `λ L² < 1`. Then

`E[exp(λ v²/2)] ≤ (2/√(1 - λL²)) * exp(λM²/(2(1 - λL²)))`.

The proof applies `gaussian_concentration_lipschitz_median_zero` to `v - M` and `M - v` and then
`subgaussian_exp_sq_moment_with_median`. -/
theorem lipschitz_exp_sq_moment_bound {n : ℕ}
    (v : (Fin n → ℝ) → ℝ) (L : ℝ) (hL : 0 < L)
    (hv_lip : LipschitzWith ⟨L, hL.le⟩ v)
    (M : ℝ)
    (h_median_le :
      (1 / 2 : ENNReal) ≤
        (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))
          {x | v x ≤ M})
    (h_median_ge :
      (1 / 2 : ENNReal) ≤
        (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))
          {x | v x ≥ M})
    (lambda : ℝ) (hlambda0 : 0 ≤ lambda) (hlambda : lambda * L ^ 2 < 1) :
    (∫ x, Real.exp (lambda * (v x) ^ 2 / 2)
        ∂(MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))) ≤
      (2 / Real.sqrt (1 - lambda * L ^ 2)) * Real.exp (lambda * M ^ 2 / (2 * (1 - lambda * L ^ 2))) := by
  classical
  let μn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have : IsProbabilityMeasure μn := inferInstance

  have hden : 0 < 1 - lambda * L ^ 2 := by nlinarith
  have hsqrt_pos : 0 < Real.sqrt (1 - lambda * L ^ 2) := Real.sqrt_pos.2 hden
  have hrhs_pos : 0 < (2 / Real.sqrt (1 - lambda * L ^ 2)) * Real.exp (lambda * M ^ 2 / (2 * (1 - lambda * L ^ 2))) :=
    mul_pos (div_pos (by norm_num) hsqrt_pos) (Real.exp_pos _)

  -- case `λ = 0`
  by_cases hlam0 : lambda = 0
  · subst hlam0
    simp only [zero_mul, zero_div, Real.exp_zero]
    have h1 : (∫ _ : Fin n → ℝ, (1 : ℝ) ∂μn) = 1 := by
      simp only [integral_const, smul_eq_mul, mul_one, Measure.real, measure_univ,
        ENNReal.toReal_one]
    rw [h1]
    simp only [sub_zero, Real.sqrt_one, div_one, mul_one]
    norm_num

  have hlam_pos : 0 < lambda := lt_of_le_of_ne hlambda0 (Ne.symm hlam0)
  have hv_meas : Measurable v := hv_lip.continuous.measurable

  -- Define the centered variable g = v - M which has median 0
  let g : (Fin n → ℝ) → ℝ := fun x => v x - M
  have hg_meas : Measurable g := hv_meas.sub measurable_const
  have hg_lip : LipschitzWith ⟨L, hL.le⟩ g := by
    exact fun x y => by simpa [g] using hv_lip x y
  have hg_med : (1 / 2 : ENNReal) ≤ μn {x | g x ≤ 0} := by
    simpa [g, sub_le_iff_le_add, add_zero] using h_median_le
  have hg_med_neg : (1 / 2 : ENNReal) ≤ μn {x | (-g x) ≤ 0} := by
    simpa [g] using h_median_ge

  -- Get the tail bound from Gaussian concentration
  have h_tail : ∀ s : ℝ, 0 < s → μn {x | g x ≥ L * s} ≤ ENNReal.ofReal (1 - stdNormalCDF s) :=
    fun s hs => gaussian_concentration_lipschitz_median_zero g L hL hg_meas hg_lip hg_med s hs
  have h_tail_neg : ∀ s : ℝ, 0 < s → μn {x | -g x ≥ L * s} ≤ ENNReal.ofReal (1 - stdNormalCDF s) :=
    fun s hs =>
      gaussian_concentration_lipschitz_median_zero (fun x => -g x) L hL (hg_meas.neg) (hg_lip.neg) hg_med_neg s hs

  have hg_int : ∀ t : ℝ, Integrable (fun x => Real.exp (t * g x)) μn := by
    intro t
    exact integrable_exp_mul_of_lipschitz_pi_gaussian (v := g) (L := L) (hL0 := hL.le) hg_lip t


  have hb' : lambda * L ^ 2 / 2 < 1 / 2 := by linarith

  have hgauss_mgf := gaussianReal_integral_exp_linear_add_quadratic (lambda * M * L) (lambda * L ^ 2 / 2) hb'

  have h1_sub : 1 - 2 * (lambda * L ^ 2 / 2) = 1 - lambda * L ^ 2 := by ring

  have hexp_combine : lambda * M ^ 2 / 2 + (lambda * M * L) ^ 2 / (2 * (1 - lambda * L ^ 2)) =
      lambda * M ^ 2 / (2 * (1 - lambda * L ^ 2)) := by
    have hden_ne : 1 - lambda * L ^ 2 ≠ 0 := hden.ne'
    field_simp
    ring

  have hsqrt_le : Real.sqrt (1 - lambda * L ^ 2) ≤ 1 := by
    have h : 1 - lambda * L ^ 2 ≤ 1 := by
      have hnn : 0 ≤ lambda * L ^ 2 := mul_nonneg hlambda0 (sq_nonneg L)
      linarith
    have hsq : Real.sqrt (1 - lambda * L ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h
    simp only [Real.sqrt_one] at hsq
    exact hsq

  have h_base : (2 : ℝ) ≤ (2 / Real.sqrt (1 - lambda * L ^ 2)) := by
    have h1 : 1 ≤ 1 / Real.sqrt (1 - lambda * L ^ 2) := by
      rw [one_le_div hsqrt_pos]
      exact hsqrt_le
    have h2 : 0 < 1 / Real.sqrt (1 - lambda * L ^ 2) := by
      exact div_pos (by norm_num) hsqrt_pos
    calc 2 = 2 * 1 := by ring
      _ ≤ 2 * (1 / Real.sqrt (1 - lambda * L ^ 2)) := by
          apply mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = 2 / Real.sqrt (1 - lambda * L ^ 2) := by ring

  have h_exp_pos : 0 < Real.exp (lambda * M ^ 2 / (2 * (1 - lambda * L ^ 2))) :=
    Real.exp_pos _

  have h_rhs_ge_2 : 2 ≤ (2 / Real.sqrt (1 - lambda * L ^ 2)) *
      Real.exp (lambda * M ^ 2 / (2 * (1 - lambda * L ^ 2))) := by
    have hlL2 : 0 ≤ lambda * L ^ 2 := mul_nonneg hlambda0 (sq_nonneg _)
    calc 2 = 2 * 1 := by ring
      _ ≤ 2 * Real.exp (lambda * M ^ 2 / (2 * (1 - lambda * L ^ 2))) := by
          apply mul_le_mul_of_nonneg_left
          · apply Real.one_le_exp
            apply div_nonneg
            · exact mul_nonneg hlambda0 (sq_nonneg _)
            · linarith [hden]
          · norm_num
      _ ≤ (2 / Real.sqrt (1 - lambda * L ^ 2)) *
          Real.exp (lambda * M ^ 2 / (2 * (1 - lambda * L ^ 2))) := by
          exact mul_le_mul h_base (le_refl _) (Real.exp_nonneg _) (by linarith)


  -- Rewrite v in terms of g: v(x) = g(x) + M
  have hv_eq_gM : ∀ x, v x = g x + M := fun x => by simp only [g]; ring
  have hint_bound := subgaussian_exp_sq_moment_with_median μn g L hL M hg_meas h_tail h_tail_neg hg_int
    lambda hlambda0 hlambda

  have hint_eq : ∫ x, Real.exp (lambda * (v x) ^ 2 / 2) ∂μn =
      ∫ x, Real.exp (lambda * (g x + M) ^ 2 / 2) ∂μn := by
    congr 1; funext x; rw [hv_eq_gM]

  rw [hint_eq]
  exact hint_bound.2

/-! ### Exported integrability lemma -/

/-- Under the hypotheses of `lipschitz_exp_sq_moment_bound`, `exp(λ v²/2)` is integrable under the
standard Gaussian. -/
theorem lipschitz_exp_sq_integrable {n : ℕ}
    (v : (Fin n → ℝ) → ℝ) (L : ℝ) (hL : 0 < L)
    (hv_lip : LipschitzWith ⟨L, hL.le⟩ v)
    (M : ℝ)
    (h_median_le :
      (1 / 2 : ENNReal) ≤
        (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))
          {x | v x ≤ M})
    (h_median_ge :
      (1 / 2 : ENNReal) ≤
        (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))
          {x | v x ≥ M})
    (lambda : ℝ) (hlambda0 : 0 ≤ lambda) (hlambda : lambda * L ^ 2 < 1) :
    Integrable (fun x : Fin n → ℝ => Real.exp (lambda * (v x) ^ 2 / 2))
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
  classical
  let μn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have : IsProbabilityMeasure μn := inferInstance
  have hv_meas : Measurable v := hv_lip.continuous.measurable

  -- Define the centered variable g = v - M which has median 0.
  let g : (Fin n → ℝ) → ℝ := fun x => v x - M
  have hg_meas : Measurable g := hv_meas.sub measurable_const
  have hg_lip : LipschitzWith ⟨L, hL.le⟩ g := by
    exact fun x y => by simpa [g] using hv_lip x y
  have hg_med : (1 / 2 : ENNReal) ≤ μn {x | g x ≤ 0} := by
    simpa [g, sub_le_iff_le_add, add_zero] using h_median_le
  have hg_med_neg : (1 / 2 : ENNReal) ≤ μn {x | (-g x) ≤ 0} := by
    simpa [g] using h_median_ge

  -- Tail bounds for g and -g from Gaussian concentration.
  have h_tail : ∀ s : ℝ, 0 < s → μn {x | g x ≥ L * s} ≤ ENNReal.ofReal (1 - stdNormalCDF s) :=
    fun s hs => gaussian_concentration_lipschitz_median_zero g L hL hg_meas hg_lip hg_med s hs
  have h_tail_neg : ∀ s : ℝ, 0 < s → μn {x | -g x ≥ L * s} ≤ ENNReal.ofReal (1 - stdNormalCDF s) :=
    fun s hs =>
      gaussian_concentration_lipschitz_median_zero (fun x => -g x) L hL (hg_meas.neg) (hg_lip.neg)
        hg_med_neg s hs

  have hg_int : ∀ t : ℝ, Integrable (fun x => Real.exp (t * g x)) μn := by
    intro t
    exact integrable_exp_mul_of_lipschitz_pi_gaussian (v := g) (L := L) (hL0 := hL.le) hg_lip t

  have hv_eq_gM : ∀ x, v x = g x + M := fun x => by simp [g, sub_eq_add_neg, add_assoc]
  have hint_bound :=
    subgaussian_exp_sq_moment_with_median μn g L hL M hg_meas h_tail h_tail_neg hg_int
      lambda hlambda0 hlambda
  refine hint_bound.1.congr ?_
  refine ae_of_all _ (fun x => ?_)
  simp [hv_eq_gM]

end
end Gaussian.RobustBorell
