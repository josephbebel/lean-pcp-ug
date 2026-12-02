import Invariance.FKMW.CubeGaussian.Swap.Basic
import ForMathlib.MeasureTheory.IntegrablePow
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
open Finset

/-!
# One-coordinate fourth-moment inequality

This file proves the algebraic inequality behind the hypercontractive estimates in the
invariance principle of Filmus–Kindler–Mossel–Wimmer: if `X` is independent of `(A, B)` and has
mean `0` and variance `1`, then `E |A + X B|⁴ ≤ E (A² + K B²)²` for a constant `K` controlled by
the third and fourth moments of `X`. With `E X³ = 0` and `E X⁴ ≤ 3` one can take `K = 3`; this
one-coordinate step, iterated over the coordinates in a Bonami-type induction, gives the `9^d`
fourth-moment bound at `p = 1/2`. The general version allows `E X³ ≠ 0`, as for the standardized
`p`-biased bit.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace CubeGaussian

variable {n : ℕ}

lemma abs_pow_four_eq_pow_four (t : ℝ) : |t| ^ (4 : ℕ) = t ^ (4 : ℕ) := by
  have h1 : |t| ^ (4 : ℕ) = |t ^ (4 : ℕ)| := by
    simp [abs_pow]
  have h2 : |t ^ (4 : ℕ)| = t ^ (4 : ℕ) := by
    have ht : 0 ≤ t ^ (4 : ℕ) := by positivity
    simp [abs_of_nonneg ht]
  exact h1.trans h2

/-- Cauchy-Schwarz inequality in integral form:
`∫ |f||g| ≤ √(∫ f²) * √(∫ g²)`. -/
lemma integral_abs_mul_le_sqrt_mul_sqrt_local
    {α : Type*} [MeasurableSpace α]
    (μ : MeasureTheory.Measure α)
    (f g : α → ℝ)
    (hf_meas : MeasureTheory.AEStronglyMeasurable f μ)
    (hg_meas : MeasureTheory.AEStronglyMeasurable g μ)
    (hf_sq_int : MeasureTheory.Integrable (fun ω => (f ω) ^ (2 : ℕ)) μ)
    (hg_sq_int : MeasureTheory.Integrable (fun ω => (g ω) ^ (2 : ℕ)) μ) :
    ∫ ω, |f ω| * |g ω| ∂μ ≤
      Real.sqrt (∫ ω, (f ω) ^ (2 : ℕ) ∂μ) * Real.sqrt (∫ ω, (g ω) ^ (2 : ℕ) ∂μ) := by
  have hf_abs_meas : MeasureTheory.AEStronglyMeasurable (fun ω => |f ω|) μ := hf_meas.norm
  have hg_abs_meas : MeasureTheory.AEStronglyMeasurable (fun ω => |g ω|) μ := hg_meas.norm
  have hf_abs_sq_int : MeasureTheory.Integrable (fun ω => (|f ω|) ^ (2 : ℕ)) μ := by
    convert hf_sq_int using 1 with ω
    simp [sq_abs]
  have hg_abs_sq_int : MeasureTheory.Integrable (fun ω => (|g ω|) ^ (2 : ℕ)) μ := by
    convert hg_sq_int using 1 with ω
    simp [sq_abs]
  have hf_abs_memLp : MeasureTheory.MemLp (fun ω => |f ω|) 2 μ :=
    (MeasureTheory.memLp_two_iff_integrable_sq hf_abs_meas).2 hf_abs_sq_int
  have hg_abs_memLp : MeasureTheory.MemLp (fun ω => |g ω|) 2 μ :=
    (MeasureTheory.memLp_two_iff_integrable_sq hg_abs_meas).2 hg_abs_sq_int
  have hf_nonneg : 0 ≤ᵐ[μ] (fun ω => |f ω|) := by
    filter_upwards with ω
    exact abs_nonneg _
  have hg_nonneg : 0 ≤ᵐ[μ] (fun ω => |g ω|) := by
    filter_upwards with ω
    exact abs_nonneg _
  have hf_abs_memLp' : MeasureTheory.MemLp (fun ω => |f ω|) (ENNReal.ofReal (2 : ℝ)) μ := by
    simpa using (hf_abs_memLp : MeasureTheory.MemLp (fun ω => |f ω|) (2 : ENNReal) μ)
  have hg_abs_memLp' : MeasureTheory.MemLp (fun ω => |g ω|) (ENNReal.ofReal (2 : ℝ)) μ := by
    simpa using (hg_abs_memLp : MeasureTheory.MemLp (fun ω => |g ω|) (2 : ENNReal) μ)
  have h :=
    MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
      (μ := μ) HolderConjugate.two_two hf_nonneg hg_nonneg
      hf_abs_memLp' hg_abs_memLp'
  simpa [Real.sqrt_eq_rpow, abs_pow, sq_abs, pow_mul] using h

/-- One-coordinate `2 → 4` inequality: if `X` is independent of `(A, B)` with `E X = E X³ = 0`,
`E X² = 1` and `E X⁴ ≤ 3`, then `E |A + X B|⁴ ≤ E (A² + 3 B²)²` (given the integrability of the
terms in the expansion). -/
lemma integral_abs_add_mul_pow_four_le_integral_sq_add_three_mul_sq_core
    {μ : MeasureTheory.Measure (Ω n)} [MeasureTheory.IsProbabilityMeasure μ]
    (A B X : Ω n → ℝ)
    (hInd : ProbabilityTheory.IndepFun X (fun ω => (A ω, B ω)) μ)
    (hA_meas : MeasureTheory.AEStronglyMeasurable A μ)
    (hB_meas : MeasureTheory.AEStronglyMeasurable B μ)
    (hX_meas : MeasureTheory.AEStronglyMeasurable X μ)
    (hAX_int : MeasureTheory.Integrable (fun ω => (A ω) ^ (3 : ℕ) * (B ω) * (X ω)) μ)
    (hA2B2_int : MeasureTheory.Integrable (fun ω => (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ)) μ)
    (hA2B2X2_int :
      MeasureTheory.Integrable (fun ω => (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) * (X ω) ^ (2 : ℕ)) μ)
    (hAB3X3_int :
      MeasureTheory.Integrable (fun ω => (A ω) * (B ω) ^ (3 : ℕ) * (X ω) ^ (3 : ℕ)) μ)
    (hB4X4_int :
      MeasureTheory.Integrable (fun ω => (B ω) ^ (4 : ℕ) * (X ω) ^ (4 : ℕ)) μ)
    (hX0 : (∫ ω, X ω ∂μ) = 0)
    (hX2 : (∫ ω, (X ω) ^ (2 : ℕ) ∂μ) = 1)
    (hX3 : (∫ ω, (X ω) ^ (3 : ℕ) ∂μ) = 0)
    (hX4 : (∫ ω, (X ω) ^ (4 : ℕ) ∂μ) ≤ 3)
    (hA4 : MeasureTheory.Integrable (fun ω => (A ω) ^ (4 : ℕ)) μ)
    (hB4 : MeasureTheory.Integrable (fun ω => (B ω) ^ (4 : ℕ)) μ) :
    (∫ ω, |A ω + X ω * B ω| ^ (4 : ℕ) ∂μ)
      ≤
    (∫ ω, ((A ω) ^ (2 : ℕ) + 3 * (B ω) ^ (2 : ℕ)) ^ (2 : ℕ) ∂μ) := by
  classical
  -- Replace `|·|^4` by `·^4` (even power).
  have habs :
      (∫ ω, |A ω + X ω * B ω| ^ (4 : ℕ) ∂μ)
        =
      (∫ ω, (A ω + X ω * B ω) ^ (4 : ℕ) ∂μ) := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards with ω
    simp [abs_pow_four_eq_pow_four]
  rw [habs]
  -- Expand `(A + X*B)^4`.
  have hexpand :
      (fun ω => (A ω + X ω * B ω) ^ (4 : ℕ))
        =
      (fun ω =>
        (A ω) ^ (4 : ℕ)
          + 4 * ((A ω) ^ (3 : ℕ) * (B ω) * (X ω))
          + 6 * ((A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) * (X ω) ^ (2 : ℕ))
          + 4 * ((A ω) * (B ω) ^ (3 : ℕ) * (X ω) ^ (3 : ℕ))
          + (B ω) ^ (4 : ℕ) * (X ω) ^ (4 : ℕ)) := by
    funext ω
    ring_nf
  -- Distribute the integral.
  have hAX2_int :
      MeasureTheory.Integrable (fun ω => (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) * (X ω) ^ (2 : ℕ)) μ :=
    hA2B2X2_int
  have hAB3_int :
      MeasureTheory.Integrable (fun ω => (A ω) * (B ω) ^ (3 : ℕ) * (X ω) ^ (3 : ℕ)) μ :=
    hAB3X3_int
  have hB4X4_int' :
      MeasureTheory.Integrable (fun ω => (B ω) ^ (4 : ℕ) * (X ω) ^ (4 : ℕ)) μ :=
    hB4X4_int
  have hInt :
      (∫ ω, (A ω + X ω * B ω) ^ (4 : ℕ) ∂μ)
        =
      (∫ ω, (A ω) ^ (4 : ℕ) ∂μ)
        + 4 * (∫ ω, (A ω) ^ (3 : ℕ) * (B ω) * (X ω) ∂μ)
        + 6 * (∫ ω, (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) * (X ω) ^ (2 : ℕ) ∂μ)
        + 4 * (∫ ω, (A ω) * (B ω) ^ (3 : ℕ) * (X ω) ^ (3 : ℕ) ∂μ)
        + (∫ ω, (B ω) ^ (4 : ℕ) * (X ω) ^ (4 : ℕ) ∂μ) := by
    have hAX_int' : MeasureTheory.Integrable (fun ω => 4 * ((A ω) ^ (3 : ℕ) * (B ω) * (X ω))) μ :=
      hAX_int.const_mul 4
    have hAX2_int' :
        MeasureTheory.Integrable (fun ω =>
          6 * ((A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) * (X ω) ^ (2 : ℕ))) μ :=
      hAX2_int.const_mul 6
    have hAB3_int' :
        MeasureTheory.Integrable (fun ω =>
          4 * ((A ω) * (B ω) ^ (3 : ℕ) * (X ω) ^ (3 : ℕ))) μ :=
      hAB3_int.const_mul 4
    have hB4X4_int'' :
        MeasureTheory.Integrable (fun ω => (B ω) ^ (4 : ℕ) * (X ω) ^ (4 : ℕ)) μ :=
      hB4X4_int'
    have hcongr :
        (fun ω => (A ω + X ω * B ω) ^ (4 : ℕ))
          =
        (fun ω =>
          (A ω) ^ (4 : ℕ)
            + 4 * ((A ω) ^ (3 : ℕ) * (B ω) * (X ω))
            + 6 * ((A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) * (X ω) ^ (2 : ℕ))
            + 4 * ((A ω) * (B ω) ^ (3 : ℕ) * (X ω) ^ (3 : ℕ))
            + (B ω) ^ (4 : ℕ) * (X ω) ^ (4 : ℕ)) := hexpand
    have h0 :
        (∫ ω, (A ω + X ω * B ω) ^ (4 : ℕ) ∂μ)
          =
        ∫ ω,
          (A ω) ^ (4 : ℕ)
            + 4 * ((A ω) ^ (3 : ℕ) * (B ω) * (X ω))
            + 6 * ((A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) * (X ω) ^ (2 : ℕ))
            + 4 * ((A ω) * (B ω) ^ (3 : ℕ) * (X ω) ^ (3 : ℕ))
            + (B ω) ^ (4 : ℕ) * (X ω) ^ (4 : ℕ) ∂μ := by
      simp [hcongr]
    rw [h0]
    let t0 : Ω n → ℝ := fun ω => (A ω) ^ (4 : ℕ)
    let t1 : Ω n → ℝ := fun ω => (A ω) ^ (3 : ℕ) * (B ω) * (X ω)
    let t2 : Ω n → ℝ := fun ω => (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) * (X ω) ^ (2 : ℕ)
    let t3 : Ω n → ℝ := fun ω => (A ω) * (B ω) ^ (3 : ℕ) * (X ω) ^ (3 : ℕ)
    let t4 : Ω n → ℝ := fun ω => (B ω) ^ (4 : ℕ) * (X ω) ^ (4 : ℕ)
    have ht0 : MeasureTheory.Integrable t0 μ := by simpa [t0] using hA4
    have ht1 : MeasureTheory.Integrable t1 μ := by simpa [t1] using hAX_int
    have ht2 : MeasureTheory.Integrable t2 μ := by simpa [t2] using hAX2_int
    have ht3 : MeasureTheory.Integrable t3 μ := by simpa [t3] using hAB3_int
    have ht4 : MeasureTheory.Integrable t4 μ := by simpa [t4] using hB4X4_int''
    have ht1' : MeasureTheory.Integrable (fun ω => (4 : ℝ) * t1 ω) μ := ht1.const_mul 4
    have ht2' : MeasureTheory.Integrable (fun ω => (6 : ℝ) * t2 ω) μ := ht2.const_mul 6
    have ht3' : MeasureTheory.Integrable (fun ω => (4 : ℝ) * t3 ω) μ := ht3.const_mul 4
    have hsum01 : MeasureTheory.Integrable (fun ω => t0 ω + (4 : ℝ) * t1 ω) μ := ht0.add ht1'
    have hsum012 : MeasureTheory.Integrable (fun ω => (t0 ω + (4 : ℝ) * t1 ω) + (6 : ℝ) * t2 ω) μ :=
      hsum01.add ht2'
    have hsum0123 :
        MeasureTheory.Integrable
          (fun ω => ((t0 ω + (4 : ℝ) * t1 ω) + (6 : ℝ) * t2 ω) + (4 : ℝ) * t3 ω) μ :=
      hsum012.add ht3'
    have hcongr' :
        (fun ω =>
          (A ω) ^ (4 : ℕ)
            + 4 * ((A ω) ^ (3 : ℕ) * (B ω) * (X ω))
            + 6 * ((A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) * (X ω) ^ (2 : ℕ))
            + 4 * ((A ω) * (B ω) ^ (3 : ℕ) * (X ω) ^ (3 : ℕ))
            + (B ω) ^ (4 : ℕ) * (X ω) ^ (4 : ℕ))
          =
        (fun ω => (((t0 ω + (4 : ℝ) * t1 ω) + (6 : ℝ) * t2 ω) + (4 : ℝ) * t3 ω) + t4 ω) := by
      funext ω
      simp [t0, t1, t2, t3, t4, add_assoc]
    have hI0 :
        (∫ ω : Ω n,
            (A ω) ^ (4 : ℕ)
              + 4 * ((A ω) ^ (3 : ℕ) * (B ω) * (X ω))
              + 6 * ((A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) * (X ω) ^ (2 : ℕ))
              + 4 * ((A ω) * (B ω) ^ (3 : ℕ) * (X ω) ^ (3 : ℕ))
              + (B ω) ^ (4 : ℕ) * (X ω) ^ (4 : ℕ) ∂μ)
          =
        ∫ ω : Ω n, (((t0 ω + (4 : ℝ) * t1 ω) + (6 : ℝ) * t2 ω) + (4 : ℝ) * t3 ω) + t4 ω ∂μ := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards with ω
      simpa using congrArg (fun f => f ω) hcongr'
    rw [hI0]
    have hI1 :
        (∫ ω : Ω n, (((t0 ω + (4 : ℝ) * t1 ω) + (6 : ℝ) * t2 ω) + (4 : ℝ) * t3 ω) + t4 ω ∂μ)
          =
        (∫ ω : Ω n, ((t0 ω + (4 : ℝ) * t1 ω) + (6 : ℝ) * t2 ω) + (4 : ℝ) * t3 ω ∂μ)
          + (∫ ω : Ω n, t4 ω ∂μ) := by
      simp [MeasureTheory.integral_add, hsum0123, ht4]
    rw [hI1]
    have hI2 :
        (∫ ω : Ω n, ((t0 ω + (4 : ℝ) * t1 ω) + (6 : ℝ) * t2 ω) + (4 : ℝ) * t3 ω ∂μ)
          =
        (∫ ω : Ω n, (t0 ω + (4 : ℝ) * t1 ω) + (6 : ℝ) * t2 ω ∂μ)
          + (∫ ω : Ω n, (4 : ℝ) * t3 ω ∂μ) := by
      simp [MeasureTheory.integral_add, hsum012, ht3']
    rw [hI2]
    have hI3 :
        (∫ ω : Ω n, (t0 ω + (4 : ℝ) * t1 ω) + (6 : ℝ) * t2 ω ∂μ)
          =
        (∫ ω : Ω n, t0 ω + (4 : ℝ) * t1 ω ∂μ)
          + (∫ ω : Ω n, (6 : ℝ) * t2 ω ∂μ) := by
      simp [MeasureTheory.integral_add, hsum01, ht2']
    rw [hI3]
    have hI4 :
        (∫ ω : Ω n, t0 ω + (4 : ℝ) * t1 ω ∂μ)
          =
        (∫ ω : Ω n, t0 ω ∂μ) + (∫ ω : Ω n, (4 : ℝ) * t1 ω ∂μ) := by
      simp [MeasureTheory.integral_add, ht0, ht1']
    rw [hI4]
    have hIt1 : (∫ ω : Ω n, (4 : ℝ) * t1 ω ∂μ) = (∫ ω : Ω n, t1 ω ∂μ) * 4 := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        (MeasureTheory.integral_const_mul (μ := μ) (4 : ℝ) t1)
    have hIt2 : (∫ ω : Ω n, (6 : ℝ) * t2 ω ∂μ) = (∫ ω : Ω n, t2 ω ∂μ) * 6 := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        (MeasureTheory.integral_const_mul (μ := μ) (6 : ℝ) t2)
    have hIt3 : (∫ ω : Ω n, (4 : ℝ) * t3 ω ∂μ) = (∫ ω : Ω n, t3 ω ∂μ) * 4 := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        (MeasureTheory.integral_const_mul (μ := μ) (4 : ℝ) t3)
    simp [t0, t1, t2, t3, t4, hIt1, hIt2, hIt3]
    ring_nf
  -- Factorization via independence: X is independent of any measurable function of (A,B).
  have hφA3B : Measurable (fun p : ℝ × ℝ => p.1 ^ (3 : ℕ) * p.2) := by fun_prop
  have hφA2B2 : Measurable (fun p : ℝ × ℝ => (p.1 ^ (2 : ℕ)) * (p.2 ^ (2 : ℕ))) := by fun_prop
  have hφAB3 : Measurable (fun p : ℝ × ℝ => p.1 * (p.2 ^ (3 : ℕ))) := by fun_prop
  have hφB4 : Measurable (fun p : ℝ × ℝ => p.2 ^ (4 : ℕ)) := by fun_prop
  have hind_A3B :
      ProbabilityTheory.IndepFun X (fun ω => (A ω) ^ (3 : ℕ) * (B ω)) μ := by
    simpa [Function.comp_def] using
      (ProbabilityTheory.IndepFun.comp (μ := μ) hInd measurable_id hφA3B)
  have hind_A2B2 :
      ProbabilityTheory.IndepFun X (fun ω => (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ)) μ := by
    simpa [Function.comp_def] using
      (ProbabilityTheory.IndepFun.comp (μ := μ) hInd measurable_id hφA2B2)
  have hind_AB3 :
      ProbabilityTheory.IndepFun X (fun ω => (A ω) * (B ω) ^ (3 : ℕ)) μ := by
    simpa [Function.comp_def] using
      (ProbabilityTheory.IndepFun.comp (μ := μ) hInd measurable_id hφAB3)
  have hind_B4 :
      ProbabilityTheory.IndepFun (fun ω => (X ω) ^ (4 : ℕ)) (fun ω => (B ω) ^ (4 : ℕ)) μ := by
    -- First project out the `B` coordinate, then map both sides by `x ↦ x^4`.
    have hind_X_B : ProbabilityTheory.IndepFun X (fun ω => B ω) μ := by
      have hφB : Measurable (fun p : ℝ × ℝ => p.2) := by fun_prop
      simpa [Function.comp_def] using
        (ProbabilityTheory.IndepFun.comp (μ := μ) hInd measurable_id hφB)
    have hpow4 : Measurable (fun x : ℝ => x ^ (4 : ℕ)) := by fun_prop
    simpa [Function.comp_def] using
      (ProbabilityTheory.IndepFun.comp (μ := μ) hind_X_B hpow4 hpow4)
  -- Odd terms vanish.
  have hodd1 : (∫ ω, (A ω) ^ (3 : ℕ) * (B ω) * (X ω) ∂μ) = 0 := by
    have hA3B_meas : MeasureTheory.AEStronglyMeasurable (fun ω => (A ω) ^ (3 : ℕ) * (B ω)) μ := by
      fun_prop
    have hfac :=
      (ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral (μ := μ)
        hind_A3B hX_meas hA3B_meas)
    have hswap :
        (∫ ω, (A ω) ^ (3 : ℕ) * (B ω) * (X ω) ∂μ)
          =
        (∫ ω, X ω * ((A ω) ^ (3 : ℕ) * (B ω)) ∂μ) := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards with ω
      ring
    rw [hswap]
    simpa [hX0, mul_assoc, mul_comm, mul_left_comm] using hfac
  have hodd3 : (∫ ω, (A ω) * (B ω) ^ (3 : ℕ) * (X ω) ^ (3 : ℕ) ∂μ) = 0 := by
    have hX3_meas : MeasureTheory.AEStronglyMeasurable (fun ω => (X ω) ^ (3 : ℕ)) μ := by
      fun_prop
    have hAB3_meas : MeasureTheory.AEStronglyMeasurable (fun ω => (A ω) * (B ω) ^ (3 : ℕ)) μ := by
      fun_prop
    have hind_X3_AB3 :
        ProbabilityTheory.IndepFun (fun ω => (X ω) ^ (3 : ℕ)) (fun ω => (A ω) * (B ω) ^ (3 : ℕ)) μ := by
      have hX3' : Measurable (fun x : ℝ => x ^ (3 : ℕ)) := by fun_prop
      simpa [Function.comp_def] using
        (ProbabilityTheory.IndepFun.comp (μ := μ) hind_AB3 hX3' measurable_id)
    have hfac :=
      (ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral (μ := μ)
        hind_X3_AB3 hX3_meas hAB3_meas)
    have hswap :
        (∫ ω, (A ω) * (B ω) ^ (3 : ℕ) * (X ω) ^ (3 : ℕ) ∂μ)
          =
        (∫ ω, (X ω) ^ (3 : ℕ) * ((A ω) * (B ω) ^ (3 : ℕ)) ∂μ) := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards with ω
      ring
    rw [hswap]
    simpa [hX3, mul_assoc, mul_comm, mul_left_comm] using hfac
  have hX2_term :
      (∫ ω, (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) * (X ω) ^ (2 : ℕ) ∂μ)
        =
      (∫ ω, (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) ∂μ) := by
    have hX2_meas : MeasureTheory.AEStronglyMeasurable (fun ω => (X ω) ^ (2 : ℕ)) μ := by
      fun_prop
    have hA2B2_meas : MeasureTheory.AEStronglyMeasurable (fun ω => (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ)) μ := by
      fun_prop
    have hind_X2_A2B2 :
        ProbabilityTheory.IndepFun (fun ω => (X ω) ^ (2 : ℕ))
          (fun ω => (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ)) μ := by
      have hX2' : Measurable (fun x : ℝ => x ^ (2 : ℕ)) := by fun_prop
      simpa [Function.comp_def] using
        (ProbabilityTheory.IndepFun.comp (μ := μ) hind_A2B2 hX2' measurable_id)
    have hfac :=
      (ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral (μ := μ)
        hind_X2_A2B2 hX2_meas hA2B2_meas)
    have hswap :
        (∫ ω, (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) * (X ω) ^ (2 : ℕ) ∂μ)
          =
        (∫ ω, (X ω) ^ (2 : ℕ) * ((A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ)) ∂μ) := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards with ω
      ring
    rw [hswap]
    simpa [hX2, mul_assoc] using hfac
  have hB4X4 :
      (∫ ω, (B ω) ^ (4 : ℕ) * (X ω) ^ (4 : ℕ) ∂μ)
        =
      (∫ ω, (B ω) ^ (4 : ℕ) ∂μ) * (∫ ω, (X ω) ^ (4 : ℕ) ∂μ) := by
    have hX4_meas : MeasureTheory.AEStronglyMeasurable (fun ω => (X ω) ^ (4 : ℕ)) μ := by
      fun_prop
    have hB4_meas : MeasureTheory.AEStronglyMeasurable (fun ω => (B ω) ^ (4 : ℕ)) μ := by
      fun_prop
    have hfac :=
      (ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral (μ := μ)
        hind_B4 hX4_meas hB4_meas)
    have hswap :
        (∫ ω, (B ω) ^ (4 : ℕ) * (X ω) ^ (4 : ℕ) ∂μ)
          =
        (∫ ω, (X ω) ^ (4 : ℕ) * ((B ω) ^ (4 : ℕ)) ∂μ) := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards with ω
      ring
    rw [hswap]
    simpa [mul_comm, mul_left_comm, mul_assoc] using hfac
  -- Substitute the vanishing terms and the bounds into the expansion.
  have hmain :
      (∫ ω, (A ω + X ω * B ω) ^ (4 : ℕ) ∂μ)
        ≤
      (∫ ω, (A ω) ^ (4 : ℕ) ∂μ)
        + 6 * (∫ ω, (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) ∂μ)
        + 3 * (∫ ω, (B ω) ^ (4 : ℕ) ∂μ) := by
    -- The odd terms vanish, the `X²` term factors, and the `X⁴` term is at most `3 ∫ B⁴`.
    have hnonnegB4 : 0 ≤ (∫ ω, (B ω) ^ (4 : ℕ) ∂μ) := by
      refine MeasureTheory.integral_nonneg ?_
      intro ω
      positivity
    have hB4X4_le :
        (∫ ω, (B ω) ^ (4 : ℕ) * (X ω) ^ (4 : ℕ) ∂μ)
          ≤ 3 * (∫ ω, (B ω) ^ (4 : ℕ) ∂μ) := by
      rw [hB4X4]
      have hmul :
          (∫ ω, (B ω) ^ (4 : ℕ) ∂μ) * (∫ ω, (X ω) ^ (4 : ℕ) ∂μ)
            ≤ (∫ ω, (B ω) ^ (4 : ℕ) ∂μ) * 3 := by
        exact mul_le_mul_of_nonneg_left hX4 hnonnegB4
      nlinarith [hmul]
    have hInt' := hInt
    nlinarith [hInt', hodd1, hodd3, hX2_term, hB4X4_le]
  -- Expand the RHS square and compare.
  have hrhs :
      (∫ ω, ((A ω) ^ (2 : ℕ) + 3 * (B ω) ^ (2 : ℕ)) ^ (2 : ℕ) ∂μ)
        =
      (∫ ω, (A ω) ^ (4 : ℕ) ∂μ)
        + 6 * (∫ ω, (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) ∂μ)
        + 9 * (∫ ω, (B ω) ^ (4 : ℕ) ∂μ) := by
    have hsquare :
        (fun ω => ((A ω) ^ (2 : ℕ) + 3 * (B ω) ^ (2 : ℕ)) ^ (2 : ℕ))
          =
        (fun ω => (A ω) ^ (4 : ℕ) + 6 * ((A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ)) + 9 * (B ω) ^ (4 : ℕ)) := by
      funext ω
      ring_nf
    have hA2B2_int' :
        MeasureTheory.Integrable (fun ω => 6 * ((A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ))) μ :=
      hA2B2_int.const_mul 6
    have hB4_int' : MeasureTheory.Integrable (fun ω => 9 * (B ω) ^ (4 : ℕ)) μ :=
      hB4.const_mul 9
    have h0 :
        (∫ ω, ((A ω) ^ (2 : ℕ) + 3 * (B ω) ^ (2 : ℕ)) ^ (2 : ℕ) ∂μ)
          =
        ∫ ω, (A ω) ^ (4 : ℕ) + 6 * ((A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ)) + 9 * (B ω) ^ (4 : ℕ) ∂μ := by
      simp [hsquare]
    rw [h0]
    have hsumAB : MeasureTheory.Integrable (fun ω => (A ω) ^ (4 : ℕ) + 6 * ((A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ))) μ :=
      hA4.add hA2B2_int'
    have hsumAll :
        MeasureTheory.Integrable
          (fun ω =>
            ((A ω) ^ (4 : ℕ) + 6 * ((A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ))) + 9 * (B ω) ^ (4 : ℕ)) μ :=
      hsumAB.add hB4_int'
    have hI :
        (∫ ω, (A ω) ^ (4 : ℕ) + 6 * ((A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ)) + 9 * (B ω) ^ (4 : ℕ) ∂μ)
          =
        (∫ ω, (A ω) ^ (4 : ℕ) + 6 * ((A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ)) ∂μ)
          + (∫ ω, 9 * (B ω) ^ (4 : ℕ) ∂μ) := by
      simpa [add_assoc, MeasureTheory.integral_add, hsumAB, hB4_int'] using
        (MeasureTheory.integral_add
          (μ := μ)
          (f := fun ω => (A ω) ^ (4 : ℕ) + 6 * ((A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ)))
          (g := fun ω => 9 * (B ω) ^ (4 : ℕ))
          hsumAB hB4_int')
    rw [hI]
    have hI' :
        (∫ ω, (A ω) ^ (4 : ℕ) + 6 * ((A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ)) ∂μ)
          =
        (∫ ω, (A ω) ^ (4 : ℕ) ∂μ) + (∫ ω, 6 * ((A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ)) ∂μ) := by
      simp [MeasureTheory.integral_add, hA4, hA2B2_int']
    rw [hI']
    have hI6 :
        (∫ ω, (6 : ℝ) * ((A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ)) ∂μ)
          =
        (∫ ω, (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) ∂μ) * 6 := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        (MeasureTheory.integral_const_mul (μ := μ) (6 : ℝ)
          (fun ω => (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ)))
    have hI9 :
        (∫ ω, (9 : ℝ) * (B ω) ^ (4 : ℕ) ∂μ)
          =
        (∫ ω, (B ω) ^ (4 : ℕ) ∂μ) * 9 := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        (MeasureTheory.integral_const_mul (μ := μ) (9 : ℝ) (fun ω => (B ω) ^ (4 : ℕ)))
    simp [hI6, hI9]
    ring_nf
  have hB4_nonneg : 0 ≤ (∫ ω, (B ω) ^ (4 : ℕ) ∂μ) := by
    refine MeasureTheory.integral_nonneg ?_
    intro ω
    positivity
  have hle_aux :
      (∫ ω, (A ω) ^ (4 : ℕ) ∂μ)
        + 6 * (∫ ω, (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) ∂μ)
        + 3 * (∫ ω, (B ω) ^ (4 : ℕ) ∂μ)
        ≤
      (∫ ω, (A ω) ^ (4 : ℕ) ∂μ)
        + 6 * (∫ ω, (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) ∂μ)
        + 9 * (∫ ω, (B ω) ^ (4 : ℕ) ∂μ) := by
    nlinarith [hB4_nonneg]
  have hfinal :
      (∫ ω, (A ω + X ω * B ω) ^ (4 : ℕ) ∂μ)
        ≤
      (∫ ω, (A ω) ^ (4 : ℕ) ∂μ)
        + 6 * (∫ ω, (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) ∂μ)
        + 9 * (∫ ω, (B ω) ^ (4 : ℕ) ∂μ) := le_trans hmain hle_aux
  exact le_trans hfinal (le_of_eq hrhs.symm)

/-- One-coordinate `2 → 4` inequality allowing `E X³ ≠ 0`: if `X` is independent of `(A, B)` with
`E X = 0`, `E X² = 1`, `|E X³| ≤ m3` and `E X⁴ ≤ m4`, and `K` satisfies `6 + 4 m3² ≤ 2K` and
`m4 + 1 ≤ K²`, then `E |A + X B|⁴ ≤ E (A² + K B²)²`.

This is the step needed for general `p`: the standardized Bernoulli coordinate has nonzero
third moment when `p ≠ 1/2`, so the term `4 A B³ X³` does not vanish. It is bounded by
Cauchy–Schwarz and absorbed into the square `(A² + K B²)²`. -/
lemma integral_abs_add_mul_pow_four_le_integral_sq_add_K_mul_sq_core
    {μ : MeasureTheory.Measure (Ω n)} [MeasureTheory.IsProbabilityMeasure μ]
    (A B X : Ω n → ℝ) (m3 m4 K : ℝ)
    (hInd : ProbabilityTheory.IndepFun X (fun ω => (A ω, B ω)) μ)
    (hA_meas : MeasureTheory.AEStronglyMeasurable A μ)
    (hB_meas : MeasureTheory.AEStronglyMeasurable B μ)
    (hX_meas : MeasureTheory.AEStronglyMeasurable X μ)
    (hAX_int : MeasureTheory.Integrable (fun ω => (A ω) ^ (3 : ℕ) * (B ω) * (X ω)) μ)
    (hA2B2_int : MeasureTheory.Integrable (fun ω => (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ)) μ)
    (hA2B2X2_int :
      MeasureTheory.Integrable (fun ω => (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) * (X ω) ^ (2 : ℕ)) μ)
    (hAB3X3_int :
      MeasureTheory.Integrable (fun ω => (A ω) * (B ω) ^ (3 : ℕ) * (X ω) ^ (3 : ℕ)) μ)
    (hB4X4_int :
      MeasureTheory.Integrable (fun ω => (B ω) ^ (4 : ℕ) * (X ω) ^ (4 : ℕ)) μ)
    (hX0 : (∫ ω, X ω ∂μ) = 0)
    (hX2 : (∫ ω, (X ω) ^ (2 : ℕ) ∂μ) = 1)
    (hX3_abs : |(∫ ω, (X ω) ^ (3 : ℕ) ∂μ)| ≤ m3)
    (hX4 : (∫ ω, (X ω) ^ (4 : ℕ) ∂μ) ≤ m4)
    (hK3 : (6 : ℝ) + 4 * (m3 ^ (2 : ℕ)) ≤ 2 * K)
    (hK4 : m4 + 1 ≤ K ^ (2 : ℕ))
    (hA4 : MeasureTheory.Integrable (fun ω => (A ω) ^ (4 : ℕ)) μ)
    (hB4 : MeasureTheory.Integrable (fun ω => (B ω) ^ (4 : ℕ)) μ) :
    (∫ ω, |A ω + X ω * B ω| ^ (4 : ℕ) ∂μ)
      ≤
    (∫ ω, ((A ω) ^ (2 : ℕ) + K * (B ω) ^ (2 : ℕ)) ^ (2 : ℕ) ∂μ) := by
  classical
  -- Replace `|·|^4` by `·^4` (even power).
  have habs :
      (∫ ω, |A ω + X ω * B ω| ^ (4 : ℕ) ∂μ)
        =
      (∫ ω, (A ω + X ω * B ω) ^ (4 : ℕ) ∂μ) := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards with ω
    simp [abs_pow_four_eq_pow_four]
  rw [habs]
  -- Expand `(A + X*B)^4`.
  have hexpand :
      (fun ω => (A ω + X ω * B ω) ^ (4 : ℕ))
        =
      (fun ω =>
        (A ω) ^ (4 : ℕ)
          + 4 * ((A ω) ^ (3 : ℕ) * (B ω) * (X ω))
          + 6 * ((A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) * (X ω) ^ (2 : ℕ))
          + 4 * ((A ω) * (B ω) ^ (3 : ℕ) * (X ω) ^ (3 : ℕ))
          + (B ω) ^ (4 : ℕ) * (X ω) ^ (4 : ℕ)) := by
    funext ω
    ring_nf
  -- Distribute the integral.
  have hInt :
      (∫ ω, (A ω + X ω * B ω) ^ (4 : ℕ) ∂μ)
        =
      (∫ ω, (A ω) ^ (4 : ℕ) ∂μ)
        + 4 * (∫ ω, (A ω) ^ (3 : ℕ) * (B ω) * (X ω) ∂μ)
        + 6 * (∫ ω, (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) * (X ω) ^ (2 : ℕ) ∂μ)
        + 4 * (∫ ω, (A ω) * (B ω) ^ (3 : ℕ) * (X ω) ^ (3 : ℕ) ∂μ)
        + (∫ ω, (B ω) ^ (4 : ℕ) * (X ω) ^ (4 : ℕ) ∂μ) := by
    have hAX_int' : MeasureTheory.Integrable (fun ω => 4 * ((A ω) ^ (3 : ℕ) * (B ω) * (X ω))) μ :=
      hAX_int.const_mul 4
    have hAX2_int' :
        MeasureTheory.Integrable (fun ω =>
          6 * ((A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) * (X ω) ^ (2 : ℕ))) μ :=
      hA2B2X2_int.const_mul 6
    have hAB3_int' :
        MeasureTheory.Integrable (fun ω =>
          4 * ((A ω) * (B ω) ^ (3 : ℕ) * (X ω) ^ (3 : ℕ))) μ :=
      hAB3X3_int.const_mul 4
    have h0 :
        (∫ ω, (A ω + X ω * B ω) ^ (4 : ℕ) ∂μ)
          =
        ∫ ω,
          (A ω) ^ (4 : ℕ)
            + 4 * ((A ω) ^ (3 : ℕ) * (B ω) * (X ω))
            + 6 * ((A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) * (X ω) ^ (2 : ℕ))
            + 4 * ((A ω) * (B ω) ^ (3 : ℕ) * (X ω) ^ (3 : ℕ))
            + (B ω) ^ (4 : ℕ) * (X ω) ^ (4 : ℕ) ∂μ := by
      simp [hexpand]
    rw [h0]
    let t0 : Ω n → ℝ := fun ω => (A ω) ^ (4 : ℕ)
    let t1 : Ω n → ℝ := fun ω => (A ω) ^ (3 : ℕ) * (B ω) * (X ω)
    let t2 : Ω n → ℝ := fun ω => (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) * (X ω) ^ (2 : ℕ)
    let t3 : Ω n → ℝ := fun ω => (A ω) * (B ω) ^ (3 : ℕ) * (X ω) ^ (3 : ℕ)
    let t4 : Ω n → ℝ := fun ω => (B ω) ^ (4 : ℕ) * (X ω) ^ (4 : ℕ)
    have ht0 : MeasureTheory.Integrable t0 μ := by simpa [t0] using hA4
    have ht1 : MeasureTheory.Integrable t1 μ := by simpa [t1] using hAX_int
    have ht2 : MeasureTheory.Integrable t2 μ := by simpa [t2] using hA2B2X2_int
    have ht3 : MeasureTheory.Integrable t3 μ := by simpa [t3] using hAB3X3_int
    have ht4 : MeasureTheory.Integrable t4 μ := by simpa [t4] using hB4X4_int
    have ht1' : MeasureTheory.Integrable (fun ω => (4 : ℝ) * t1 ω) μ := ht1.const_mul 4
    have ht2' : MeasureTheory.Integrable (fun ω => (6 : ℝ) * t2 ω) μ := ht2.const_mul 6
    have ht3' : MeasureTheory.Integrable (fun ω => (4 : ℝ) * t3 ω) μ := ht3.const_mul 4
    have hsum01 : MeasureTheory.Integrable (fun ω => t0 ω + (4 : ℝ) * t1 ω) μ := ht0.add ht1'
    have hsum012 : MeasureTheory.Integrable (fun ω => (t0 ω + (4 : ℝ) * t1 ω) + (6 : ℝ) * t2 ω) μ :=
      hsum01.add ht2'
    have hsum0123 :
        MeasureTheory.Integrable
          (fun ω => ((t0 ω + (4 : ℝ) * t1 ω) + (6 : ℝ) * t2 ω) + (4 : ℝ) * t3 ω) μ :=
      hsum012.add ht3'
    have hcongr' :
        (fun ω =>
          (A ω) ^ (4 : ℕ)
            + 4 * ((A ω) ^ (3 : ℕ) * (B ω) * (X ω))
            + 6 * ((A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) * (X ω) ^ (2 : ℕ))
            + 4 * ((A ω) * (B ω) ^ (3 : ℕ) * (X ω) ^ (3 : ℕ))
            + (B ω) ^ (4 : ℕ) * (X ω) ^ (4 : ℕ))
          =
        (fun ω => (((t0 ω + (4 : ℝ) * t1 ω) + (6 : ℝ) * t2 ω) + (4 : ℝ) * t3 ω) + t4 ω) := by
      funext ω
      simp [t0, t1, t2, t3, t4, add_assoc]
    have hI0 :
        (∫ ω : Ω n,
            (A ω) ^ (4 : ℕ)
              + 4 * ((A ω) ^ (3 : ℕ) * (B ω) * (X ω))
              + 6 * ((A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) * (X ω) ^ (2 : ℕ))
              + 4 * ((A ω) * (B ω) ^ (3 : ℕ) * (X ω) ^ (3 : ℕ))
              + (B ω) ^ (4 : ℕ) * (X ω) ^ (4 : ℕ) ∂μ)
          =
        ∫ ω : Ω n, (((t0 ω + (4 : ℝ) * t1 ω) + (6 : ℝ) * t2 ω) + (4 : ℝ) * t3 ω) + t4 ω ∂μ := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards with ω
      simpa using congrArg (fun f => f ω) hcongr'
    rw [hI0]
    have hI1 :
        (∫ ω : Ω n, (((t0 ω + (4 : ℝ) * t1 ω) + (6 : ℝ) * t2 ω) + (4 : ℝ) * t3 ω) + t4 ω ∂μ)
          =
        (∫ ω : Ω n, ((t0 ω + (4 : ℝ) * t1 ω) + (6 : ℝ) * t2 ω) + (4 : ℝ) * t3 ω ∂μ)
          + (∫ ω : Ω n, t4 ω ∂μ) := by
      simp [MeasureTheory.integral_add, hsum0123, ht4]
    rw [hI1]
    have hI2 :
        (∫ ω : Ω n, ((t0 ω + (4 : ℝ) * t1 ω) + (6 : ℝ) * t2 ω) + (4 : ℝ) * t3 ω ∂μ)
          =
        (∫ ω : Ω n, (t0 ω + (4 : ℝ) * t1 ω) + (6 : ℝ) * t2 ω ∂μ)
          + (∫ ω : Ω n, (4 : ℝ) * t3 ω ∂μ) := by
      simp [MeasureTheory.integral_add, hsum012, ht3']
    rw [hI2]
    have hI3 :
        (∫ ω : Ω n, (t0 ω + (4 : ℝ) * t1 ω) + (6 : ℝ) * t2 ω ∂μ)
          =
        (∫ ω : Ω n, t0 ω + (4 : ℝ) * t1 ω ∂μ)
          + (∫ ω : Ω n, (6 : ℝ) * t2 ω ∂μ) := by
      simp [MeasureTheory.integral_add, hsum01, ht2']
    rw [hI3]
    have hI4 :
        (∫ ω : Ω n, t0 ω + (4 : ℝ) * t1 ω ∂μ)
          =
        (∫ ω : Ω n, t0 ω ∂μ) + (∫ ω : Ω n, (4 : ℝ) * t1 ω ∂μ) := by
      simp [MeasureTheory.integral_add, ht0, ht1']
    rw [hI4]
    have hIt1 : (∫ ω : Ω n, (4 : ℝ) * t1 ω ∂μ) = (∫ ω : Ω n, t1 ω ∂μ) * 4 := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        (MeasureTheory.integral_const_mul (μ := μ) (4 : ℝ) t1)
    have hIt2 : (∫ ω : Ω n, (6 : ℝ) * t2 ω ∂μ) = (∫ ω : Ω n, t2 ω ∂μ) * 6 := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        (MeasureTheory.integral_const_mul (μ := μ) (6 : ℝ) t2)
    have hIt3 : (∫ ω : Ω n, (4 : ℝ) * t3 ω ∂μ) = (∫ ω : Ω n, t3 ω ∂μ) * 4 := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        (MeasureTheory.integral_const_mul (μ := μ) (4 : ℝ) t3)
    simp [t0, t1, t2, t3, t4, hIt1, hIt2, hIt3]
    ring_nf
  -- Factorization via independence: X is independent of any measurable function of (A,B).
  have hφA3B : Measurable (fun p : ℝ × ℝ => p.1 ^ (3 : ℕ) * p.2) := by fun_prop
  have hφA2B2 : Measurable (fun p : ℝ × ℝ => (p.1 ^ (2 : ℕ)) * (p.2 ^ (2 : ℕ))) := by fun_prop
  have hφAB3 : Measurable (fun p : ℝ × ℝ => p.1 * (p.2 ^ (3 : ℕ))) := by fun_prop
  have hφB4 : Measurable (fun p : ℝ × ℝ => p.2 ^ (4 : ℕ)) := by fun_prop
  have hind_A3B :
      ProbabilityTheory.IndepFun X (fun ω => (A ω) ^ (3 : ℕ) * (B ω)) μ := by
    simpa [Function.comp_def] using
      (ProbabilityTheory.IndepFun.comp (μ := μ) hInd measurable_id hφA3B)
  have hind_A2B2 :
      ProbabilityTheory.IndepFun X (fun ω => (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ)) μ := by
    simpa [Function.comp_def] using
      (ProbabilityTheory.IndepFun.comp (μ := μ) hInd measurable_id hφA2B2)
  have hind_AB3 :
      ProbabilityTheory.IndepFun X (fun ω => (A ω) * (B ω) ^ (3 : ℕ)) μ := by
    simpa [Function.comp_def] using
      (ProbabilityTheory.IndepFun.comp (μ := μ) hInd measurable_id hφAB3)
  have hind_B4 :
      ProbabilityTheory.IndepFun (fun ω => (X ω) ^ (4 : ℕ)) (fun ω => (B ω) ^ (4 : ℕ)) μ := by
    have hind_X_B : ProbabilityTheory.IndepFun X (fun ω => B ω) μ := by
      have hφB : Measurable (fun p : ℝ × ℝ => p.2) := by fun_prop
      simpa [Function.comp_def] using
        (ProbabilityTheory.IndepFun.comp (μ := μ) hInd measurable_id hφB)
    have hpow4 : Measurable (fun x : ℝ => x ^ (4 : ℕ)) := by fun_prop
    simpa [Function.comp_def] using
      (ProbabilityTheory.IndepFun.comp (μ := μ) hind_X_B hpow4 hpow4)
  -- Odd `X` term vanishes using `E[X] = 0`.
  have hodd1 : (∫ ω, (A ω) ^ (3 : ℕ) * (B ω) * (X ω) ∂μ) = 0 := by
    have hA3B_meas : MeasureTheory.AEStronglyMeasurable (fun ω => (A ω) ^ (3 : ℕ) * (B ω)) μ := by
      fun_prop
    have hfac :=
      (ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral (μ := μ)
        hind_A3B hX_meas hA3B_meas)
    have hswap :
        (∫ ω, (A ω) ^ (3 : ℕ) * (B ω) * (X ω) ∂μ)
          =
        (∫ ω, X ω * ((A ω) ^ (3 : ℕ) * (B ω)) ∂μ) := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards with ω
      ring
    rw [hswap]
    simpa [hX0, mul_assoc, mul_comm, mul_left_comm] using hfac
  -- `X^2` term factors to `E[X^2] = 1`.
  have hX2_term :
      (∫ ω, (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) * (X ω) ^ (2 : ℕ) ∂μ)
        =
      (∫ ω, (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) ∂μ) := by
    have hX2_meas : MeasureTheory.AEStronglyMeasurable (fun ω => (X ω) ^ (2 : ℕ)) μ := by
      fun_prop
    have hA2B2_meas : MeasureTheory.AEStronglyMeasurable (fun ω => (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ)) μ := by
      fun_prop
    have hind_X2_A2B2 :
        ProbabilityTheory.IndepFun (fun ω => (X ω) ^ (2 : ℕ))
          (fun ω => (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ)) μ := by
      have hX2' : Measurable (fun x : ℝ => x ^ (2 : ℕ)) := by fun_prop
      simpa [Function.comp_def] using
        (ProbabilityTheory.IndepFun.comp (μ := μ) hind_A2B2 hX2' measurable_id)
    have hfac :=
      (ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral (μ := μ)
        hind_X2_A2B2 hX2_meas hA2B2_meas)
    have hswap :
        (∫ ω, (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) * (X ω) ^ (2 : ℕ) ∂μ)
          =
        (∫ ω, (X ω) ^ (2 : ℕ) * ((A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ)) ∂μ) := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards with ω
      ring
    rw [hswap]
    simpa [hX2, mul_assoc] using hfac
  -- `X^4` term factorizes and is bounded by `m4`.
  have hB4X4 :
      (∫ ω, (B ω) ^ (4 : ℕ) * (X ω) ^ (4 : ℕ) ∂μ)
        =
      (∫ ω, (B ω) ^ (4 : ℕ) ∂μ) * (∫ ω, (X ω) ^ (4 : ℕ) ∂μ) := by
    have hX4_meas : MeasureTheory.AEStronglyMeasurable (fun ω => (X ω) ^ (4 : ℕ)) μ := by
      fun_prop
    have hB4_meas : MeasureTheory.AEStronglyMeasurable (fun ω => (B ω) ^ (4 : ℕ)) μ := by
      fun_prop
    have hfac :=
      (ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral (μ := μ)
        hind_B4 hX4_meas hB4_meas)
    have hswap :
        (∫ ω, (B ω) ^ (4 : ℕ) * (X ω) ^ (4 : ℕ) ∂μ)
          =
        (∫ ω, (X ω) ^ (4 : ℕ) * ((B ω) ^ (4 : ℕ)) ∂μ) := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards with ω
      ring
    rw [hswap]
    simpa [mul_comm, mul_left_comm, mul_assoc] using hfac
  have hnonnegB4 : 0 ≤ (∫ ω, (B ω) ^ (4 : ℕ) ∂μ) := by
    refine MeasureTheory.integral_nonneg ?_
    intro ω
    positivity
  have hB4X4_le :
      (∫ ω, (B ω) ^ (4 : ℕ) * (X ω) ^ (4 : ℕ) ∂μ)
        ≤ m4 * (∫ ω, (B ω) ^ (4 : ℕ) ∂μ) := by
    rw [hB4X4]
    have hmul :
        (∫ ω, (B ω) ^ (4 : ℕ) ∂μ) * (∫ ω, (X ω) ^ (4 : ℕ) ∂μ)
          ≤ (∫ ω, (B ω) ^ (4 : ℕ) ∂μ) * m4 := by
      exact mul_le_mul_of_nonneg_left hX4 hnonnegB4
    nlinarith [hmul]
  -- Control the `X^3` term by Cauchy-Schwarz.
  have hX3_meas : MeasureTheory.AEStronglyMeasurable (fun ω => (X ω) ^ (3 : ℕ)) μ := by
    fun_prop
  have hAB3_meas : MeasureTheory.AEStronglyMeasurable (fun ω => (A ω) * (B ω) ^ (3 : ℕ)) μ := by
    fun_prop
  have hind_X3_AB3 :
      ProbabilityTheory.IndepFun (fun ω => (X ω) ^ (3 : ℕ)) (fun ω => (A ω) * (B ω) ^ (3 : ℕ)) μ := by
    have hX3' : Measurable (fun x : ℝ => x ^ (3 : ℕ)) := by fun_prop
    simpa [Function.comp_def] using
      (ProbabilityTheory.IndepFun.comp (μ := μ) hind_AB3 hX3' measurable_id)
  have hfac3 :=
    (ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral (μ := μ)
      hind_X3_AB3 hX3_meas hAB3_meas)
  have hswap3 :
      (∫ ω, (A ω) * (B ω) ^ (3 : ℕ) * (X ω) ^ (3 : ℕ) ∂μ)
        =
      (∫ ω, (X ω) ^ (3 : ℕ) * ((A ω) * (B ω) ^ (3 : ℕ)) ∂μ) := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards with ω
    ring
  have hAB3X3_eq :
      (∫ ω, (A ω) * (B ω) ^ (3 : ℕ) * (X ω) ^ (3 : ℕ) ∂μ)
        =
      (∫ ω, (X ω) ^ (3 : ℕ) ∂μ) * (∫ ω, (A ω) * (B ω) ^ (3 : ℕ) ∂μ) := by
    rw [hswap3]
    simpa [mul_assoc, mul_comm, mul_left_comm] using hfac3
  have hAB3_le_sqrt :
      |(∫ ω, (A ω) * (B ω) ^ (3 : ℕ) ∂μ)|
        ≤
      Real.sqrt (∫ ω, (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) ∂μ) *
        Real.sqrt (∫ ω, (B ω) ^ (4 : ℕ) ∂μ) := by
    have htri :
        |(∫ ω, (A ω) * (B ω) ^ (3 : ℕ) ∂μ)|
          ≤
        ∫ ω, |(A ω) * (B ω) ^ (3 : ℕ)| ∂μ := by
      simpa using (MeasureTheory.norm_integral_le_integral_norm (f := fun ω => (A ω) * (B ω) ^ (3 : ℕ)) (μ := μ))
    have hnorm :
        (fun ω => ‖(A ω) * (B ω) ^ (3 : ℕ)‖) = (fun ω => |A ω| * |B ω| ^ (3 : ℕ)) := by
      funext ω
      simp only [norm_mul, norm_eq_abs, norm_pow]
    have hcs :
        ∫ ω, |A ω| * |B ω| ^ (3 : ℕ) ∂μ
          ≤
        Real.sqrt (∫ ω, (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) ∂μ) *
          Real.sqrt (∫ ω, (B ω) ^ (4 : ℕ) ∂μ) := by
      -- Cauchy–Schwarz with `f = A*B` and `g = B^2`.
      have hmeas_f : MeasureTheory.AEStronglyMeasurable (fun ω => (A ω) * (B ω)) μ := by
        fun_prop
      have hmeas_g : MeasureTheory.AEStronglyMeasurable (fun ω => (B ω) ^ (2 : ℕ)) μ := by
        fun_prop
      have hf_sq : MeasureTheory.Integrable (fun ω => ((A ω) * (B ω)) ^ (2 : ℕ)) μ := by
        have : (fun ω => ((A ω) * (B ω)) ^ (2 : ℕ)) = (fun ω => (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ)) := by
          funext ω
          ring_nf
        simpa [this] using hA2B2_int
      have hg_sq : MeasureTheory.Integrable (fun ω => ((B ω) ^ (2 : ℕ)) ^ (2 : ℕ)) μ := by
        have : (fun ω => ((B ω) ^ (2 : ℕ)) ^ (2 : ℕ)) = (fun ω => (B ω) ^ (4 : ℕ)) := by
          funext ω
          ring_nf
        simpa [this] using hB4
      have hcs0 :=
        integral_abs_mul_le_sqrt_mul_sqrt_local
          (μ := μ) (f := fun ω => (A ω) * (B ω)) (g := fun ω => (B ω) ^ (2 : ℕ))
          hmeas_f hmeas_g hf_sq hg_sq
      have hleft' :
          (∫ ω, |A ω| * |B ω| * (B ω) ^ (2 : ℕ) ∂μ)
            =
          ∫ ω, |A ω| * |B ω| ^ (3 : ℕ) ∂μ := by
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards with ω
        have hsq : (B ω) ^ (2 : ℕ) = |B ω| ^ (2 : ℕ) := by
          simp only [pow_two, abs_mul_abs_self]
        simp only [hsq, pow_succ, pow_zero, mul_comm, mul_one, abs_mul_abs_self, mul_left_comm]
      have hright1 :
          Real.sqrt (∫ ω, ((A ω) * (B ω)) ^ (2 : ℕ) ∂μ)
            =
          Real.sqrt (∫ ω, (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) ∂μ) := by
        congr 1
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards with ω
        ring_nf
      have hright2 :
          Real.sqrt (∫ ω, ((B ω) ^ (2 : ℕ)) ^ (2 : ℕ) ∂μ)
            =
          Real.sqrt (∫ ω, (B ω) ^ (4 : ℕ) ∂μ) := by
        congr 1
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards with ω
        ring_nf
      have hcs0' :
          (∫ ω, |A ω| * |B ω| * (B ω) ^ (2 : ℕ) ∂μ)
            ≤
          Real.sqrt (∫ ω, (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) ∂μ) *
            Real.sqrt (∫ ω, (B ω) ^ (4 : ℕ) ∂μ) := by
        simpa [abs_mul, abs_pow, mul_assoc, mul_left_comm, mul_comm, hright1, hright2] using hcs0
      simpa [hleft'] using hcs0'
    have hnorm' :
        ∫ ω, ‖(A ω) * (B ω) ^ (3 : ℕ)‖ ∂μ = ∫ ω, |A ω| * |B ω| ^ (3 : ℕ) ∂μ := by
      simp only [norm_mul, norm_eq_abs, norm_pow]
    exact le_trans (by simpa [hnorm'] using htri) hcs
  have hAB3X3_abs :
      |(∫ ω, (A ω) * (B ω) ^ (3 : ℕ) * (X ω) ^ (3 : ℕ) ∂μ)|
        ≤
      m3 *
        (Real.sqrt (∫ ω, (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) ∂μ) *
          Real.sqrt (∫ ω, (B ω) ^ (4 : ℕ) ∂μ)) := by
    -- Factor the term and bound `|E[X^3]|` and `|E[A*B^3]|`.
    rw [hAB3X3_eq]
    have hm3 : 0 ≤ m3 := le_trans (abs_nonneg _) hX3_abs
    have hmul :
        |(∫ ω, (X ω) ^ (3 : ℕ) ∂μ)| * |(∫ ω, (A ω) * (B ω) ^ (3 : ℕ) ∂μ)|
          ≤
        m3 *
          (Real.sqrt (∫ ω, (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) ∂μ) *
            Real.sqrt (∫ ω, (B ω) ^ (4 : ℕ) ∂μ)) := by
      exact mul_le_mul hX3_abs hAB3_le_sqrt (abs_nonneg _) hm3
    simpa [abs_mul, mul_assoc, mul_left_comm, mul_comm] using hmul
  -- Combine the bounds on the terms of the expansion.
  set Ia : ℝ := (∫ ω, (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) ∂μ) with hIa
  set Ib : ℝ := (∫ ω, (B ω) ^ (4 : ℕ) ∂μ) with hIb
  have hIa_nonneg : 0 ≤ Ia := by
    rw [hIa]
    refine MeasureTheory.integral_nonneg ?_
    intro ω
    positivity
  have hIb_nonneg : 0 ≤ Ib := by
    rw [hIb]
    refine MeasureTheory.integral_nonneg ?_
    intro ω
    positivity
  have hAB3X3_le :
      4 * (∫ ω, (A ω) * (B ω) ^ (3 : ℕ) * (X ω) ^ (3 : ℕ) ∂μ)
        ≤
      (4 * (m3 ^ (2 : ℕ))) * Ia + Ib := by
    have hle1 :
        4 * (∫ ω, (A ω) * (B ω) ^ (3 : ℕ) * (X ω) ^ (3 : ℕ) ∂μ)
          ≤ 4 * |(∫ ω, (A ω) * (B ω) ^ (3 : ℕ) * (X ω) ^ (3 : ℕ) ∂μ)| := by
      exact mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
    have hle2 :
        4 * |(∫ ω, (A ω) * (B ω) ^ (3 : ℕ) * (X ω) ^ (3 : ℕ) ∂μ)|
          ≤
        4 * m3 *
          (Real.sqrt Ia * Real.sqrt Ib) := by
      have htmp :
          |(∫ ω, (A ω) * (B ω) ^ (3 : ℕ) * (X ω) ^ (3 : ℕ) ∂μ)|
            ≤ m3 * (Real.sqrt Ia * Real.sqrt Ib) := by
        have := hAB3X3_abs
        simpa [hIa, hIb, mul_assoc, mul_left_comm, mul_comm] using this
      have h4 : 0 ≤ (4 : ℝ) := by norm_num
      simpa [mul_assoc] using (mul_le_mul_of_nonneg_left htmp h4)
    have hle3 :
        4 * m3 * (Real.sqrt Ia * Real.sqrt Ib)
          ≤ (4 * (m3 ^ (2 : ℕ))) * Ia + Ib := by
      -- `4*m3*sqrtIa*sqrtIb ≤ (2*m3*sqrtIa)^2 + (sqrtIb)^2 = 4*m3^2*Ia + Ib`.
      have hsqIa : (Real.sqrt Ia) ^ (2 : ℕ) = Ia := by
        simpa [pow_two] using (Real.sq_sqrt hIa_nonneg)
      have hsqIb : (Real.sqrt Ib) ^ (2 : ℕ) = Ib := by
        simpa [pow_two] using (Real.sq_sqrt hIb_nonneg)
      have h :=
          (two_mul_le_add_sq (2 * m3 * Real.sqrt Ia) (Real.sqrt Ib) :
            2 * (2 * m3 * Real.sqrt Ia) * Real.sqrt Ib ≤
              (2 * m3 * Real.sqrt Ia) ^ (2 : ℕ) + (Real.sqrt Ib) ^ (2 : ℕ))
      have hL :
          2 * (2 * m3 * Real.sqrt Ia) * Real.sqrt Ib
            = 4 * m3 * (Real.sqrt Ia * Real.sqrt Ib) := by
        ring_nf
      have hR :
          (2 * m3 * Real.sqrt Ia) ^ (2 : ℕ) + (Real.sqrt Ib) ^ (2 : ℕ)
            = (4 * (m3 ^ (2 : ℕ))) * Ia + Ib := by
        calc
          (2 * m3 * Real.sqrt Ia) ^ (2 : ℕ) + (Real.sqrt Ib) ^ (2 : ℕ)
              =
            (4 * (m3 ^ (2 : ℕ))) * (Real.sqrt Ia) ^ (2 : ℕ) + (Real.sqrt Ib) ^ (2 : ℕ) := by
              ring_nf
          _ = (4 * (m3 ^ (2 : ℕ))) * Ia + Ib := by
              simp [hsqIa, hsqIb, mul_assoc]
      simpa [hL, hR] using h
    exact le_trans (le_trans hle1 hle2) hle3
  have hmain :
      (∫ ω, (A ω + X ω * B ω) ^ (4 : ℕ) ∂μ)
        ≤
      (∫ ω, (A ω) ^ (4 : ℕ) ∂μ)
        + (6 + 4 * (m3 ^ (2 : ℕ))) * Ia
        + (m4 + 1) * Ib := by
    have hI0 : (∫ ω, (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) * (X ω) ^ (2 : ℕ) ∂μ) = Ia := by
      simpa [hIa] using hX2_term
    have hI4 : (∫ ω, (B ω) ^ (4 : ℕ) * (X ω) ^ (4 : ℕ) ∂μ) ≤ m4 * Ib := by
      simpa [hIb, mul_assoc, mul_comm, mul_left_comm] using hB4X4_le
    have hAB3X3_le' : 4 * (∫ ω, (A ω) * (B ω) ^ (3 : ℕ) * (X ω) ^ (3 : ℕ) ∂μ) ≤ (4 * (m3 ^ (2 : ℕ))) * Ia + Ib :=
      hAB3X3_le
    have hInt' := hInt
    nlinarith [hInt', hodd1, hI0, hI4, hAB3X3_le']
  -- Expand the RHS square.
  have hrhs :
      (∫ ω, ((A ω) ^ (2 : ℕ) + K * (B ω) ^ (2 : ℕ)) ^ (2 : ℕ) ∂μ)
        =
      (∫ ω, (A ω) ^ (4 : ℕ) ∂μ)
        + (2 * K) * Ia
        + (K ^ (2 : ℕ)) * Ib := by
    have hsquare :
        (fun ω => ((A ω) ^ (2 : ℕ) + K * (B ω) ^ (2 : ℕ)) ^ (2 : ℕ))
          =
        (fun ω => (A ω) ^ (4 : ℕ) + (2 * K) * ((A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ)) + (K ^ (2 : ℕ)) * (B ω) ^ (4 : ℕ)) := by
      funext ω
      ring_nf
    have h0 :
        (∫ ω, ((A ω) ^ (2 : ℕ) + K * (B ω) ^ (2 : ℕ)) ^ (2 : ℕ) ∂μ)
          =
        ∫ ω, (A ω) ^ (4 : ℕ) + (2 * K) * ((A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ)) + (K ^ (2 : ℕ)) * (B ω) ^ (4 : ℕ) ∂μ := by
      simp [hsquare]
    rw [h0]
    have hA2B2_int' :
        MeasureTheory.Integrable (fun ω => (2 * K) * ((A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ))) μ :=
      hA2B2_int.const_mul (2 * K)
    have hB4_int' :
        MeasureTheory.Integrable (fun ω => (K ^ (2 : ℕ)) * (B ω) ^ (4 : ℕ)) μ :=
      hB4.const_mul (K ^ (2 : ℕ))
    have hsumAB :
        MeasureTheory.Integrable (fun ω => (A ω) ^ (4 : ℕ) + (2 * K) * ((A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ))) μ :=
      hA4.add hA2B2_int'
    have hI :
        (∫ ω, (A ω) ^ (4 : ℕ) + (2 * K) * ((A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ)) + (K ^ (2 : ℕ)) * (B ω) ^ (4 : ℕ) ∂μ)
          =
        (∫ ω, (A ω) ^ (4 : ℕ) ∂μ)
          + (∫ ω, (2 * K) * ((A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ)) ∂μ)
          + (∫ ω, (K ^ (2 : ℕ)) * (B ω) ^ (4 : ℕ) ∂μ) := by
      have hsumAll :
          MeasureTheory.Integrable
            (fun ω =>
              ((A ω) ^ (4 : ℕ) + (2 * K) * ((A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ)))
                + (K ^ (2 : ℕ)) * (B ω) ^ (4 : ℕ)) μ :=
        hsumAB.add hB4_int'
      have hI1 :
          (∫ ω,
              ((A ω) ^ (4 : ℕ) + (2 * K) * ((A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ)))
                + (K ^ (2 : ℕ)) * (B ω) ^ (4 : ℕ) ∂μ)
            =
          (∫ ω, (A ω) ^ (4 : ℕ) + (2 * K) * ((A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ)) ∂μ)
            + (∫ ω, (K ^ (2 : ℕ)) * (B ω) ^ (4 : ℕ) ∂μ) := by
        simpa [MeasureTheory.integral_add, add_assoc] using
          (MeasureTheory.integral_add
            (μ := μ)
            (f := fun ω =>
              (A ω) ^ (4 : ℕ) + (2 * K) * ((A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ)))
            (g := fun ω => (K ^ (2 : ℕ)) * (B ω) ^ (4 : ℕ))
            hsumAB hB4_int')
      rw [hI1]
      have hI2 :
          (∫ ω, (A ω) ^ (4 : ℕ) + (2 * K) * ((A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ)) ∂μ)
            =
          (∫ ω, (A ω) ^ (4 : ℕ) ∂μ)
            + (∫ ω, (2 * K) * ((A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ)) ∂μ) := by
        simp [MeasureTheory.integral_add, hA4, hA2B2_int']
      rw [hI2]
    rw [hI]
    simp only [mul_assoc, integral_const_mul, add_comm, add_assoc, hIa, hIb]
    try ring_nf
    try
      simpa using
        (MeasureTheory.integral_const_mul (μ := μ) (r := (K ^ (2 : ℕ)))
          (f := fun ω : Ω n => (B ω) ^ (4 : ℕ)))
  -- Compare the coefficients of `Ia` and `Ib`.
  have hIa_le : (6 + 4 * (m3 ^ (2 : ℕ))) * Ia ≤ (2 * K) * Ia := by
    exact mul_le_mul_of_nonneg_right hK3 hIa_nonneg
  have hIb_le : (m4 + 1) * Ib ≤ (K ^ (2 : ℕ)) * Ib := by
    exact mul_le_mul_of_nonneg_right hK4 hIb_nonneg
  have hcoeff :
      (6 + 4 * (m3 ^ (2 : ℕ))) * Ia + (m4 + 1) * Ib ≤ (2 * K) * Ia + (K ^ (2 : ℕ)) * Ib :=
    add_le_add hIa_le hIb_le
  have hmain' :
      (∫ ω, (A ω + X ω * B ω) ^ (4 : ℕ) ∂μ)
        ≤
      (∫ ω, (A ω) ^ (4 : ℕ) ∂μ) + (2 * K) * Ia + (K ^ (2 : ℕ)) * Ib := by
    have hcoeff' :=
      add_le_add_left hcoeff (∫ ω, (A ω) ^ (4 : ℕ) ∂μ)
    have := le_trans hmain (by
      simpa [add_assoc, add_left_comm, add_comm, mul_assoc] using hcoeff')
    simpa [add_assoc, add_left_comm, add_comm, mul_assoc] using this
  simpa [hrhs, add_assoc, add_left_comm, add_comm, mul_assoc] using hmain'

end CubeGaussian

end

end Invariance.FKMW
