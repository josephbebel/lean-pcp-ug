import Invariance.FKMW.PolySplit.AsPoly
import Invariance.FKMW.CubeGaussian.Swap.Basic
import Invariance.FKMW.PolySplit.Fourth.SupportHelpers
import Invariance.FKMW.PolySplit.L2Identity
import Invariance.FKMW.CubeGaussian.Moments.HigherHalf
import Invariance.FKMW.CubeGaussian.Moments.IntegrableHalf
import ForMathlib.MeasureTheory.IntegrablePow
import ForMathlib.Analysis.SpecialFunctions.SqrtBounds
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
open Finset

/-!
# The `2 → 4` hypercontractive inequality on the hybrid space at `p = 1/2`

In the Lindeberg replacement argument a *stage* `s` is the hybrid vector `replaceOn X Y s` on the
common cube/Gaussian space: Gaussian on the coordinates in `s`, standardized uniform bits
(`±1`) elsewhere. This file proves that every multilinear polynomial `q` of degree at most `d`
satisfies, at every stage,
`E |q|⁴ ≤ 9^d · (E |q|²)²`
(`integral_eval_replaceOn_abs_pow_four_le_pow9_degree_mul_sq_integral_eval_replaceOn_pow_two`).

The proof is Bonami's induction on the variables. Each coordinate `X` of the hybrid vector has
`E X = E X³ = 0`, `E X² = 1` and `E X⁴ ≤ 3`; for `X` independent of `(A, B)` this gives
`E (A + X B)⁴ ≤ E A⁴ + 6 E A²B² + 9 E B⁴` (`integral_add_mul_pow_four_le`). Splitting
`q = A + x_k B` with `B` of degree at most `d - 1`, the induction hypotheses for `A` and `B`, the
Cauchy–Schwarz bound on `E A²B²` and the orthogonality `E q² = E A² + E B²` close the step.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace CubeGaussian
open Boolean ForMathlib

variable {n : ℕ}

/-!
`supportedOnHalfLegacy` and `supportedOnHalfLegacy_empty_iff` duplicate `supportedOn` and
`supportedOn_empty_iff` from `Invariance.FKMW.PolySplit.Fourth.SupportHelpers`; the rest of this
file uses `supportedOn`.
-/

/-- Every monomial of `q` with nonzero coefficient uses only variables in `vars`; the same
predicate as `supportedOn`. -/
def supportedOnHalfLegacy (q : MultilinearPoly n) (vars : Finset (Fin n)) : Prop :=
  ∀ S : Finset (Fin n), q.coeff S ≠ 0 → S ⊆ vars

lemma supportedOnHalfLegacy_empty_iff (q : MultilinearPoly n) :
    supportedOnHalfLegacy (n := n) q ∅ ↔ (∀ S : Finset (Fin n), S ≠ ∅ → q.coeff S = 0) := by
  constructor
  · intro h S hS
    by_contra hne
    have : S ⊆ (∅ : Finset (Fin n)) := h S (by simpa using hne)
    have : S = ∅ := (Finset.subset_empty).1 this
    exact hS this
  · intro h S hS
    have : S = ∅ := by
      by_contra hne
      have : q.coeff S = 0 := h S hne
      exact hS this
    subst this
    exact Finset.empty_subset _

/-! ### One-coordinate `replaceOn` moments at `p = 1/2` -/

lemma integral_replaceOn_pow_three_eq_zero_half (s : Finset (Fin n)) (k : Fin n) :
    ∫ ω : Ω n,
      (LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s k ω) ^ (3 : ℕ)
      ∂(μΩ (n := n) (1 / 2 : ℝ)) = 0 := by
  classical
  by_cases hk : k ∈ s
  ·
    have hs : insert k s = s := by simp [Finset.insert_eq_of_mem hk]
    have h :=
      CubeGaussian.integral_replaceOn_insert_pow_three_eq_zero_half (n := n) (s := s) (k := k)
    simpa [μΩ, hs] using h
  ·
    have h :=
      CubeGaussian.integral_replaceOn_pow_three_eq_zero_of_not_mem_half (n := n) (s := s) (k := k) hk
    simpa [μΩ] using h

lemma integral_replaceOn_pow_four_le_three_half (s : Finset (Fin n)) (k : Fin n) :
    (∫ ω : Ω n,
        (LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s k ω) ^ (4 : ℕ)
        ∂(μΩ (n := n) (1 / 2 : ℝ))) ≤ (3 : ℝ) := by
  classical
  -- Work with `μ` directly to avoid simp loops on the `μΩ` abbrev.
  dsimp [μΩ]
  by_cases hk : k ∈ s
  ·
    have hEq :
        (∫ ω : Ω n,
            (LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s k ω) ^ (4 : ℕ)
            ∂(μ (n := n) (1 / 2 : ℝ)))
          =
        (∫ ω : Ω n, ((ω k).2) ^ (4 : ℕ) ∂(μ (n := n) (1 / 2 : ℝ))) := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards with ω
      simp [LindebergTelescope.replaceOn, hk, Y]
    rw [hEq]
    have hGauss :
        (∫ ω : Ω n, ((ω k).2) ^ (4 : ℕ) ∂(μ (n := n) (1 / 2 : ℝ))) = 3 := by
      simpa using
        integral_gaussCoord_pow_four_eq_three (n := n) (p0 := (1 / 2 : ℝ)) (by norm_num) (by norm_num) k
    have hhalf : (1 / 2 : ℝ) = (2⁻¹ : ℝ) := by norm_num
    have hGauss' :
        (∫ ω : Ω n, ((ω k).2) ^ (4 : ℕ) ∂(μ (n := n) (2⁻¹ : ℝ))) = 3 := by
      simpa [hhalf] using hGauss
    simp [hGauss']
  ·
    have hEq :
        (∫ ω : Ω n,
            (LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s k ω) ^ (4 : ℕ)
            ∂(μ (n := n) (1 / 2 : ℝ))) = 1 := by
      simpa using
        integral_replaceOn_pow_four_eq_one_of_not_mem_half (n := n) (s := s) (k := k) hk
    nlinarith [hEq]

/-! ### Even powers -/

lemma abs_pow_two_eq_pow_two (t : ℝ) : |t| ^ (2 : ℕ) = t ^ (2 : ℕ) := by
  have h1 : |t| ^ (2 : ℕ) = |t ^ (2 : ℕ)| := by
    simp [abs_pow]
  have h2 : |t ^ (2 : ℕ)| = t ^ (2 : ℕ) := by
    have ht : 0 ≤ t ^ (2 : ℕ) := by positivity
    simp [abs_of_nonneg ht]
  exact h1.trans h2

lemma abs_pow_four_eq_pow_four (t : ℝ) : |t| ^ (4 : ℕ) = t ^ (4 : ℕ) := by
  have h1 : |t| ^ (4 : ℕ) = |t ^ (4 : ℕ)| := by
    simp [abs_pow]
  have h2 : |t ^ (4 : ℕ)| = t ^ (4 : ℕ) := by
    have ht : 0 ≤ t ^ (4 : ℕ) := by positivity
    simp [abs_of_nonneg ht]
  exact h1.trans h2

/-! ### Cauchy–Schwarz for integrals -/

lemma integral_abs_mul_le_sqrt_mul_sqrt_local'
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
  -- `integral_mul_le_Lp_mul_Lq_of_nonneg` expects the exponents as `ENNReal.ofReal 2`.
  have hf_abs_memLp' : MeasureTheory.MemLp (fun ω => |f ω|) (ENNReal.ofReal (2 : ℝ)) μ := by
    simpa using (hf_abs_memLp : MeasureTheory.MemLp (fun ω => |f ω|) (2 : ENNReal) μ)
  have hg_abs_memLp' : MeasureTheory.MemLp (fun ω => |g ω|) (ENNReal.ofReal (2 : ℝ)) μ := by
    simpa using (hg_abs_memLp : MeasureTheory.MemLp (fun ω => |g ω|) (2 : ENNReal) μ)
  have h :=
    MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
      (μ := μ) HolderConjugate.two_two hf_nonneg hg_nonneg
      hf_abs_memLp' hg_abs_memLp'
  simpa [Real.sqrt_eq_rpow, abs_pow_two_eq_pow_two, sq_abs, pow_mul] using h

/-! ### One-step fourth-moment recursion -/

lemma abs_le_one_add_abs_pow_four (x : ℝ) : |x| ≤ 1 + |x| ^ (4 : ℕ) := by
  by_cases hle : |x| ≤ 1
  · have hpow_nonneg : 0 ≤ |x| ^ (4 : ℕ) := by positivity
    linarith
  · have hgt : 1 < |x| := lt_of_not_ge hle
    have hpow3 : 1 ≤ |x| ^ (3 : ℕ) := one_le_pow₀ (le_of_lt hgt)
    have hpow4 : |x| ≤ |x| ^ (4 : ℕ) := by
      calc
        |x| = |x| * 1 := by ring
        _ ≤ |x| * (|x| ^ (3 : ℕ)) := by
          exact mul_le_mul_of_nonneg_left hpow3 (abs_nonneg _)
        _ = |x| ^ (4 : ℕ) := by ring
    nlinarith [hpow4]

lemma integrable_pow_two_of_integrable_pow_four_local
    {α : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
    [MeasureTheory.IsFiniteMeasure μ] {f : α → ℝ}
    (hf_meas : MeasureTheory.AEStronglyMeasurable f μ)
    (hf4 : MeasureTheory.Integrable (fun x => f x ^ (4 : ℕ)) μ) :
    MeasureTheory.Integrable (fun x => f x ^ (2 : ℕ)) μ := by
  exact MeasureTheory.integrable_pow_two_of_integrable_pow_four (μ := μ) hf_meas hf4

lemma integrable_of_integrable_pow_four_local
    {α : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
    [MeasureTheory.IsFiniteMeasure μ] {f : α → ℝ}
    (hf_meas : MeasureTheory.AEStronglyMeasurable f μ)
    (hf4 : MeasureTheory.Integrable (fun x => f x ^ (4 : ℕ)) μ) :
    MeasureTheory.Integrable f μ := by
  have hf2 :
      MeasureTheory.Integrable (fun x => f x ^ (2 : ℕ)) μ :=
    integrable_pow_two_of_integrable_pow_four_local (μ := μ) hf_meas hf4
  exact MeasureTheory.integrable_of_integrable_sq (μ := μ) hf_meas hf2

lemma integrable_A3B_of_A4_A2B2
    {α : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
    [MeasureTheory.IsFiniteMeasure μ]
    (A B : α → ℝ)
    (hA_meas : MeasureTheory.AEStronglyMeasurable A μ)
    (hB_meas : MeasureTheory.AEStronglyMeasurable B μ)
    (hA4 : MeasureTheory.Integrable (fun x => A x ^ (4 : ℕ)) μ)
    (hA2B2 : MeasureTheory.Integrable (fun x => A x ^ (2 : ℕ) * B x ^ (2 : ℕ)) μ) :
    MeasureTheory.Integrable (fun x => A x ^ (3 : ℕ) * B x) μ := by
  have hA2_sq :
      MeasureTheory.Integrable (fun x => ((A x) ^ (2 : ℕ)) ^ (2 : ℕ)) μ := by
    convert hA4 using 1 with x
    ring_nf
  have hAB_sq :
      MeasureTheory.Integrable (fun x => ((A x) * (B x)) ^ (2 : ℕ)) μ := by
    convert hA2B2 using 1 with x
    ring_nf
  have hA2_meas :
      MeasureTheory.AEStronglyMeasurable (fun x => A x ^ (2 : ℕ)) μ := by
    simpa [Pi.pow_def] using (hA_meas.pow 2)
  have hAB_meas :
      MeasureTheory.AEStronglyMeasurable (fun x => A x * B x) μ := by
    simpa [Pi.mul_def] using (hA_meas.mul hB_meas)
  have hmul :
      MeasureTheory.Integrable (fun x => (A x ^ (2 : ℕ)) * (A x * B x)) μ :=
    MeasureTheory.integrable_mul_of_integrable_sq
      (μ := μ) hA2_meas hAB_meas hA2_sq hAB_sq
  refine hmul.congr ?_
  filter_upwards with x
  ring_nf

lemma integrable_AB3_of_A2B2_B4
    {α : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
    [MeasureTheory.IsFiniteMeasure μ]
    (A B : α → ℝ)
    (hA_meas : MeasureTheory.AEStronglyMeasurable A μ)
    (hB_meas : MeasureTheory.AEStronglyMeasurable B μ)
    (hA2B2 : MeasureTheory.Integrable (fun x => A x ^ (2 : ℕ) * B x ^ (2 : ℕ)) μ)
    (hB4 : MeasureTheory.Integrable (fun x => B x ^ (4 : ℕ)) μ) :
    MeasureTheory.Integrable (fun x => A x * B x ^ (3 : ℕ)) μ := by
  have hAB_sq :
      MeasureTheory.Integrable (fun x => ((A x) * (B x)) ^ (2 : ℕ)) μ := by
    convert hA2B2 using 1 with x
    ring_nf
  have hB2_sq :
      MeasureTheory.Integrable (fun x => ((B x) ^ (2 : ℕ)) ^ (2 : ℕ)) μ := by
    convert hB4 using 1 with x
    ring_nf
  have hAB_meas :
      MeasureTheory.AEStronglyMeasurable (fun x => A x * B x) μ := by
    simpa [Pi.mul_def] using (hA_meas.mul hB_meas)
  have hB2_meas :
      MeasureTheory.AEStronglyMeasurable (fun x => B x ^ (2 : ℕ)) μ := by
    simpa [Pi.pow_def] using (hB_meas.pow 2)
  have hmul :
      MeasureTheory.Integrable (fun x => (A x * B x) * (B x ^ (2 : ℕ))) μ :=
    MeasureTheory.integrable_mul_of_integrable_sq
      (μ := μ) hAB_meas hB2_meas hAB_sq hB2_sq
  refine hmul.congr ?_
  filter_upwards with x
  ring

lemma integral_add_five
    {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    (f₁ f₂ f₃ f₄ f₅ : α → ℝ)
    (hf₁ : MeasureTheory.Integrable f₁ μ)
    (hf₂ : MeasureTheory.Integrable f₂ μ)
    (hf₃ : MeasureTheory.Integrable f₃ μ)
    (hf₄ : MeasureTheory.Integrable f₄ μ)
    (hf₅ : MeasureTheory.Integrable f₅ μ) :
    (∫ x, (f₁ x + f₂ x + f₃ x + f₄ x + f₅ x) ∂μ)
      =
    (∫ x, f₁ x ∂μ) + (∫ x, f₂ x ∂μ) + (∫ x, f₃ x ∂μ) + (∫ x, f₄ x ∂μ) + (∫ x, f₅ x ∂μ) := by
  have h12 :
      (∫ x, (f₁ x + f₂ x) ∂μ) = (∫ x, f₁ x ∂μ) + (∫ x, f₂ x ∂μ) :=
    MeasureTheory.integral_add hf₁ hf₂
  have h34 :
      (∫ x, (f₃ x + f₄ x) ∂μ) = (∫ x, f₃ x ∂μ) + (∫ x, f₄ x ∂μ) :=
    MeasureTheory.integral_add hf₃ hf₄
  have h1234 :
      (∫ x, ((f₁ x + f₂ x) + (f₃ x + f₄ x)) ∂μ)
        =
      ((∫ x, f₁ x ∂μ) + (∫ x, f₂ x ∂μ)) + ((∫ x, f₃ x ∂μ) + (∫ x, f₄ x ∂μ)) := by
    calc
      (∫ x, ((f₁ x + f₂ x) + (f₃ x + f₄ x)) ∂μ)
          =
        (∫ x, (f₁ x + f₂ x) ∂μ) + (∫ x, (f₃ x + f₄ x) ∂μ) :=
          MeasureTheory.integral_add (hf₁.add hf₂) (hf₃.add hf₄)
      _ =
        ((∫ x, f₁ x ∂μ) + (∫ x, f₂ x ∂μ)) + (∫ x, (f₃ x + f₄ x) ∂μ) := by
          rw [h12]
      _ =
        ((∫ x, f₁ x ∂μ) + (∫ x, f₂ x ∂μ)) + ((∫ x, f₃ x ∂μ) + (∫ x, f₄ x ∂μ)) := by
          rw [h34]
  calc
    (∫ x, (f₁ x + f₂ x + f₃ x + f₄ x + f₅ x) ∂μ)
        =
      (∫ x, ((f₁ x + f₂ x) + (f₃ x + f₄ x) + f₅ x) ∂μ) := by
        congr 1
        funext x
        ring
    _ =
      (∫ x, ((f₁ x + f₂ x) + (f₃ x + f₄ x)) ∂μ) + (∫ x, f₅ x ∂μ) := by
        exact MeasureTheory.integral_add (hf₁.add hf₂ |>.add (hf₃.add hf₄)) hf₅
    _ =
      (((∫ x, f₁ x ∂μ) + (∫ x, f₂ x ∂μ)) + ((∫ x, f₃ x ∂μ) + (∫ x, f₄ x ∂μ)))
        + (∫ x, f₅ x ∂μ) := by
        rw [h1234]
    _ =
      (∫ x, f₁ x ∂μ) + (∫ x, f₂ x ∂μ) + (∫ x, f₃ x ∂μ) + (∫ x, f₄ x ∂μ) + (∫ x, f₅ x ∂μ) := by
        ring

lemma integral_const_pow_eq
    {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    [MeasureTheory.IsProbabilityMeasure μ] (c : ℝ) (m : ℕ) :
    (∫ _, (c ^ m) ∂μ) = c ^ m := by
  simp only [MeasureTheory.integral_const, MeasureTheory.probReal_univ, smul_eq_mul, one_mul]

lemma integral_add_mul_pow_four_le
    {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α) [MeasureTheory.IsFiniteMeasure μ]
    (A B X : α → ℝ)
    (hAX_indep : IndepFun X (fun ω => (A ω, B ω)) μ)
    (hX_meas : MeasureTheory.AEStronglyMeasurable X μ)
    (hA_meas : MeasureTheory.AEStronglyMeasurable A μ)
    (hB_meas : MeasureTheory.AEStronglyMeasurable B μ)
    (hX1 : ∫ ω, X ω ∂μ = 0)
    (hX2 : ∫ ω, (X ω) ^ (2 : ℕ) ∂μ = 1)
    (hX3 : ∫ ω, (X ω) ^ (3 : ℕ) ∂μ = 0)
    (hX4 : (∫ ω, (X ω) ^ (4 : ℕ) ∂μ) ≤ (3 : ℝ))
    (hX4_int : MeasureTheory.Integrable (fun ω => (X ω) ^ (4 : ℕ)) μ)
    (hA4 : MeasureTheory.Integrable (fun ω => (A ω) ^ (4 : ℕ)) μ)
    (hA2B2 : MeasureTheory.Integrable (fun ω => (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ)) μ)
    (hB4 : MeasureTheory.Integrable (fun ω => (B ω) ^ (4 : ℕ)) μ) :
    (∫ ω, (A ω + X ω * B ω) ^ (4 : ℕ) ∂μ)
      ≤
    (∫ ω, (A ω) ^ (4 : ℕ) ∂μ)
      + 6 * (∫ ω, (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) ∂μ)
      + 9 * (∫ ω, (B ω) ^ (4 : ℕ) ∂μ) := by
  classical
  -- Expand `(A + X*B)^4` pointwise and integrate termwise. Odd moments of `X` vanish.
  -- This is Bonami's one-coordinate step.
  have hAX_meas : MeasureTheory.AEStronglyMeasurable (fun ω => (A ω, B ω)) μ :=
    hA_meas.prodMk hB_meas
  have hX2_int : MeasureTheory.Integrable (fun ω => (X ω) ^ (2 : ℕ)) μ := by
    have hX2_sq_int : MeasureTheory.Integrable (fun ω => ((X ω) ^ (2 : ℕ)) ^ (2 : ℕ)) μ := by
      refine hX4_int.congr ?_
      filter_upwards with ω
      have hpow : (2 : ℕ) * 2 = 4 := by norm_num
      calc
        (X ω) ^ (4 : ℕ) = (X ω) ^ ((2 : ℕ) * 2) := by simp [hpow]
        _ = ((X ω) ^ (2 : ℕ)) ^ (2 : ℕ) := by
          simpa [Pi.pow_def] using (pow_mul (X ω) 2 2)
    exact MeasureTheory.integrable_of_integrable_sq (μ := μ) (f := fun ω => (X ω) ^ (2 : ℕ))
      (by simpa [Pi.pow_def] using (hX_meas.pow 2)) (by simpa [Pi.pow_def, pow_two] using hX2_sq_int)
  -- Integrability of `A^2`, `B^2` from `A^4`, `B^4`.
  have hA2_int : MeasureTheory.Integrable (fun ω => (A ω) ^ (2 : ℕ)) μ := by
    have hA2_sq_int : MeasureTheory.Integrable (fun ω => ((A ω) ^ (2 : ℕ)) ^ (2 : ℕ)) μ := by
      refine hA4.congr ?_
      filter_upwards with ω
      have hpow : (2 : ℕ) * 2 = 4 := by norm_num
      calc
        (A ω) ^ (4 : ℕ) = (A ω) ^ ((2 : ℕ) * 2) := by simp [hpow]
        _ = ((A ω) ^ (2 : ℕ)) ^ (2 : ℕ) := by
          simpa [Pi.pow_def] using (pow_mul (A ω) 2 2)
    exact MeasureTheory.integrable_of_integrable_sq (μ := μ) (f := fun ω => (A ω) ^ (2 : ℕ))
      (by simpa [Pi.pow_def] using (hA_meas.pow 2)) (by simpa [Pi.pow_def, pow_two] using hA2_sq_int)
  have hB2_int : MeasureTheory.Integrable (fun ω => (B ω) ^ (2 : ℕ)) μ := by
    have hB2_sq_int : MeasureTheory.Integrable (fun ω => ((B ω) ^ (2 : ℕ)) ^ (2 : ℕ)) μ := by
      refine hB4.congr ?_
      filter_upwards with ω
      have hpow : (2 : ℕ) * 2 = 4 := by norm_num
      calc
        (B ω) ^ (4 : ℕ) = (B ω) ^ ((2 : ℕ) * 2) := by simp [hpow]
        _ = ((B ω) ^ (2 : ℕ)) ^ (2 : ℕ) := by
          simpa [Pi.pow_def] using (pow_mul (B ω) 2 2)
    exact MeasureTheory.integrable_of_integrable_sq (μ := μ) (f := fun ω => (B ω) ^ (2 : ℕ))
      (by simpa [Pi.pow_def] using (hB_meas.pow 2)) (by simpa [Pi.pow_def, pow_two] using hB2_sq_int)
  -- Expand `(A + X*B)^4` and integrate.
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
  -- Independence factorization for odd/even powers.
  have hφA3B : Measurable (fun p : ℝ × ℝ => p.1 ^ (3 : ℕ) * p.2) := by fun_prop
  have hφA2B2 : Measurable (fun p : ℝ × ℝ => (p.1 ^ (2 : ℕ)) * (p.2 ^ (2 : ℕ))) := by fun_prop
  have hφAB3 : Measurable (fun p : ℝ × ℝ => p.1 * (p.2 ^ (3 : ℕ))) := by fun_prop
  have hind_A3B :
      IndepFun X (fun ω => (A ω) ^ (3 : ℕ) * (B ω)) μ := by
    simpa [Function.comp_def] using (IndepFun.comp (μ := μ) hAX_indep measurable_id hφA3B)
  have hind_A2B2 :
      IndepFun X (fun ω => (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ)) μ := by
    simpa [Function.comp_def] using (IndepFun.comp (μ := μ) hAX_indep measurable_id hφA2B2)
  have hind_AB3 :
      IndepFun X (fun ω => (A ω) * (B ω) ^ (3 : ℕ)) μ := by
    simpa [Function.comp_def] using (IndepFun.comp (μ := μ) hAX_indep measurable_id hφAB3)
  have hind_X_B : IndepFun X B μ := by
    have hφB : Measurable (fun p : ℝ × ℝ => p.2) := by fun_prop
    simpa [Function.comp_def] using (IndepFun.comp (μ := μ) hAX_indep measurable_id hφB)
  have hind_B4 :
      IndepFun (fun ω => (X ω) ^ (4 : ℕ)) (fun ω => (B ω) ^ (4 : ℕ)) μ := by
    have hX4_meas : Measurable (fun x : ℝ => x ^ (4 : ℕ)) := by fun_prop
    have hB4_meas : Measurable (fun x : ℝ => x ^ (4 : ℕ)) := by fun_prop
    simpa [Function.comp_def] using (IndepFun.comp (μ := μ) hind_X_B hX4_meas hB4_meas)
  -- Odd terms vanish.
  have hodd1 : (∫ ω, (A ω) ^ (3 : ℕ) * (B ω) * (X ω) ∂μ) = 0 := by
    have hA3B_meas : MeasureTheory.AEStronglyMeasurable (fun ω => (A ω) ^ (3 : ℕ) * (B ω)) μ := by
      fun_prop
    have hfac :=
      (hind_A3B.integral_fun_mul_eq_mul_integral (μ := μ) hX_meas hA3B_meas)
    have hswap :
        (∫ ω, (A ω) ^ (3 : ℕ) * (B ω) * (X ω) ∂μ) =
          (∫ ω, X ω * ((A ω) ^ (3 : ℕ) * (B ω)) ∂μ) := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards with ω
      ring
    rw [hswap.symm] at hfac
    simpa [hX1, mul_assoc, mul_comm, mul_left_comm] using hfac
  have hodd3 : (∫ ω, (A ω) * (B ω) ^ (3 : ℕ) * (X ω) ^ (3 : ℕ) ∂μ) = 0 := by
    have hX3_meas : MeasureTheory.AEStronglyMeasurable (fun ω => (X ω) ^ (3 : ℕ)) μ := by
      fun_prop
    have hAB3_meas : MeasureTheory.AEStronglyMeasurable (fun ω => (A ω) * (B ω) ^ (3 : ℕ)) μ := by
      fun_prop
    have hind_X3_AB3 :
        IndepFun (fun ω => (X ω) ^ (3 : ℕ)) (fun ω => (A ω) * (B ω) ^ (3 : ℕ)) μ := by
      have hX3' : Measurable (fun x : ℝ => x ^ (3 : ℕ)) := by fun_prop
      simpa [Function.comp_def] using (IndepFun.comp (μ := μ) hind_AB3 hX3' measurable_id)
    have hfac :=
      (hind_X3_AB3.integral_fun_mul_eq_mul_integral (μ := μ) hX3_meas hAB3_meas)
    have hswap :
        (∫ ω, (A ω) * (B ω) ^ (3 : ℕ) * (X ω) ^ (3 : ℕ) ∂μ) =
          (∫ ω, (X ω) ^ (3 : ℕ) * ((A ω) * (B ω) ^ (3 : ℕ)) ∂μ) := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards with ω
      ring
    rw [hswap.symm] at hfac
    simpa [hX3, mul_assoc, mul_comm, mul_left_comm] using hfac
  -- Even `X^2` term factors with `E[X^2]=1`.
  have hX2_term :
      (∫ ω, (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) * (X ω) ^ (2 : ℕ) ∂μ)
        =
      (∫ ω, (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) ∂μ) := by
    have hX2_meas : MeasureTheory.AEStronglyMeasurable (fun ω => (X ω) ^ (2 : ℕ)) μ := by
      fun_prop
    have hA2B2_meas : MeasureTheory.AEStronglyMeasurable (fun ω => (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ)) μ := by
      fun_prop
    have hind_X2_A2B2 :
        IndepFun (fun ω => (X ω) ^ (2 : ℕ)) (fun ω => (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ)) μ := by
      have hX2' : Measurable (fun x : ℝ => x ^ (2 : ℕ)) := by fun_prop
      simpa [Function.comp_def] using (IndepFun.comp (μ := μ) hind_A2B2 hX2' measurable_id)
    have hfac :=
      (hind_X2_A2B2.integral_mul_eq_mul_integral (μ := μ) hX2_meas hA2B2_meas)
    have hfac' :
        (∫ ω, (X ω) ^ (2 : ℕ) * ((A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ)) ∂μ)
          =
        (∫ ω, (X ω) ^ (2 : ℕ) ∂μ) * (∫ ω, (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) ∂μ) := by
      simpa [Pi.mul_apply] using hfac
    have hswap :
        (∫ ω, (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) * (X ω) ^ (2 : ℕ) ∂μ)
          =
        (∫ ω, (X ω) ^ (2 : ℕ) * ((A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ)) ∂μ) := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards with ω
      ring
    calc
      (∫ ω, (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) * (X ω) ^ (2 : ℕ) ∂μ)
          =
        (∫ ω, (X ω) ^ (2 : ℕ) * ((A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ)) ∂μ) := hswap
      _ =
        (∫ ω, (X ω) ^ (2 : ℕ) ∂μ) * (∫ ω, (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) ∂μ) := hfac'
      _ = (∫ ω, (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) ∂μ) := by simp [hX2]
  -- Bound the `X^4` term via `E[X^4] ≤ 3`.
  have hB4X4 :
      (∫ ω, (B ω) ^ (4 : ℕ) * (X ω) ^ (4 : ℕ) ∂μ)
        =
      (∫ ω, (B ω) ^ (4 : ℕ) ∂μ) * (∫ ω, (X ω) ^ (4 : ℕ) ∂μ) := by
    have hX4_meas : MeasureTheory.AEStronglyMeasurable (fun ω => (X ω) ^ (4 : ℕ)) μ := by
      fun_prop
    have hB4_meas : MeasureTheory.AEStronglyMeasurable (fun ω => (B ω) ^ (4 : ℕ)) μ := by
      fun_prop
    have hfac :=
      (hind_B4.integral_mul_eq_mul_integral (μ := μ) hX4_meas hB4_meas)
    simpa [mul_comm, mul_left_comm, mul_assoc] using hfac
  have hX4B4_le :
      (∫ ω, (X ω) ^ (4 : ℕ) * (B ω) ^ (4 : ℕ) ∂μ)
        ≤ 3 * (∫ ω, (B ω) ^ (4 : ℕ) ∂μ) := by
    have hnonnegB4 : 0 ≤ (∫ ω, (B ω) ^ (4 : ℕ) ∂μ) := by
      refine MeasureTheory.integral_nonneg ?_
      intro ω
      positivity
    have hB4X4' :
        (∫ ω, (X ω) ^ (4 : ℕ) * (B ω) ^ (4 : ℕ) ∂μ)
          =
        (∫ ω, (X ω) ^ (4 : ℕ) ∂μ) * (∫ ω, (B ω) ^ (4 : ℕ) ∂μ) := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hB4X4
    rw [hB4X4']
    have :
        (∫ ω, (X ω) ^ (4 : ℕ) ∂μ) * (∫ ω, (B ω) ^ (4 : ℕ) ∂μ)
          ≤ 3 * (∫ ω, (B ω) ^ (4 : ℕ) ∂μ) := by
      have := mul_le_mul_of_nonneg_right hX4 hnonnegB4
      simpa [mul_assoc, mul_left_comm, mul_comm] using this
    nlinarith [this]
  have h_int :
      (∫ ω, (A ω + X ω * B ω) ^ (4 : ℕ) ∂μ)
        =
      (∫ ω, (A ω) ^ (4 : ℕ) ∂μ)
        + 4 * (∫ ω, (A ω) ^ (3 : ℕ) * (B ω) * (X ω) ∂μ)
        + 6 * (∫ ω, (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) * (X ω) ^ (2 : ℕ) ∂μ)
        + 4 * (∫ ω, (A ω) * (B ω) ^ (3 : ℕ) * (X ω) ^ (3 : ℕ) ∂μ)
        + (∫ ω, (B ω) ^ (4 : ℕ) * (X ω) ^ (4 : ℕ) ∂μ) := by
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
    have hX_int : MeasureTheory.Integrable (fun ω => X ω) μ :=
      integrable_of_integrable_pow_four_local (μ := μ) hX_meas hX4_int
    have hA3B_int : MeasureTheory.Integrable (fun ω => (A ω) ^ (3 : ℕ) * (B ω)) μ :=
      integrable_A3B_of_A4_A2B2 (μ := μ) A B hA_meas hB_meas hA4 hA2B2
    have hAX_int : MeasureTheory.Integrable (fun ω => (A ω) ^ (3 : ℕ) * (B ω) * (X ω)) μ := by
      have hprod : MeasureTheory.Integrable (fun ω => X ω * ((A ω) ^ (3 : ℕ) * (B ω))) μ :=
        hind_A3B.integrable_mul hX_int hA3B_int
      simpa [mul_assoc, mul_comm, mul_left_comm] using hprod
    have hAX_int' : MeasureTheory.Integrable (fun ω => 4 * ((A ω) ^ (3 : ℕ) * (B ω) * (X ω))) μ := hAX_int.const_mul 4
    have hA2B2X2_int :
        MeasureTheory.Integrable (fun ω => (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) * (X ω) ^ (2 : ℕ)) μ := by
      have hX2_meas : MeasureTheory.AEStronglyMeasurable (fun ω => (X ω) ^ (2 : ℕ)) μ := by
        fun_prop
      have hA2B2_meas :
          MeasureTheory.AEStronglyMeasurable (fun ω => (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ)) μ := by
        fun_prop
      have hind_X2_A2B2 :
          IndepFun (fun ω => (X ω) ^ (2 : ℕ)) (fun ω => (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ)) μ := by
        have hX2' : Measurable (fun x : ℝ => x ^ (2 : ℕ)) := by fun_prop
        simpa [Function.comp_def] using (IndepFun.comp (μ := μ) hind_A2B2 hX2' measurable_id)
      have hprod : MeasureTheory.Integrable
          (fun ω => (X ω) ^ (2 : ℕ) * ((A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ))) μ :=
        hind_X2_A2B2.integrable_mul hX2_int hA2B2
      simpa [mul_assoc, mul_comm, mul_left_comm] using hprod
    have hX2_int' :
        MeasureTheory.Integrable (fun ω => 6 * ((A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) * (X ω) ^ (2 : ℕ))) μ :=
      hA2B2X2_int.const_mul 6
    have hX3_int : MeasureTheory.Integrable (fun ω => (X ω) ^ (3 : ℕ)) μ := by
      have hX2_sq :
          MeasureTheory.Integrable (fun ω => ((X ω) ^ (2 : ℕ)) ^ (2 : ℕ)) μ := by
        convert hX4_int using 1 with ω
        ring_nf
      have hX_sq :
          MeasureTheory.Integrable (fun ω => (X ω) ^ (2 : ℕ)) μ := hX2_int
      have hX_mul_X2 :
          MeasureTheory.Integrable (fun ω => X ω * ((X ω) ^ (2 : ℕ))) μ :=
        MeasureTheory.integrable_mul_of_integrable_sq
          (μ := μ) hX_meas (by simpa [Pi.pow_def] using (hX_meas.pow 2)) hX_sq hX2_sq
      simpa [pow_succ', mul_assoc, mul_comm, mul_left_comm] using hX_mul_X2
    have hAB3_int : MeasureTheory.Integrable (fun ω => (A ω) * (B ω) ^ (3 : ℕ)) μ :=
      integrable_AB3_of_A2B2_B4 (μ := μ) A B hA_meas hB_meas hA2B2 hB4
    have hAB3X3_int : MeasureTheory.Integrable (fun ω => (A ω) * (B ω) ^ (3 : ℕ) * (X ω) ^ (3 : ℕ)) μ := by
      have hprod : MeasureTheory.Integrable (fun ω => (X ω) ^ (3 : ℕ) * ((A ω) * (B ω) ^ (3 : ℕ))) μ :=
        (by
          have hX3' : Measurable (fun x : ℝ => x ^ (3 : ℕ)) := by fun_prop
          have hind_X3_AB3 :
              IndepFun (fun ω => (X ω) ^ (3 : ℕ)) (fun ω => (A ω) * (B ω) ^ (3 : ℕ)) μ := by
            simpa [Function.comp_def] using (IndepFun.comp (μ := μ) hind_AB3 hX3' measurable_id)
          exact hind_X3_AB3.integrable_mul hX3_int hAB3_int)
      simpa [mul_assoc, mul_comm, mul_left_comm] using hprod
    have hX3_int' :
        MeasureTheory.Integrable (fun ω => 4 * ((A ω) * (B ω) ^ (3 : ℕ) * (X ω) ^ (3 : ℕ))) μ := by
      simpa using hAB3X3_int.const_mul (4 : ℝ)
    have hB4X4_int :
        MeasureTheory.Integrable (fun ω => (B ω) ^ (4 : ℕ) * (X ω) ^ (4 : ℕ)) μ := by
      have hprod : MeasureTheory.Integrable (fun ω => (X ω) ^ (4 : ℕ) * (B ω) ^ (4 : ℕ)) μ :=
        hind_B4.integrable_mul hX4_int hB4
      simpa [mul_assoc, mul_comm, mul_left_comm] using hprod
    have hX4_int' :
        MeasureTheory.Integrable (fun ω => (B ω) ^ (4 : ℕ) * (X ω) ^ (4 : ℕ)) μ := hB4X4_int
    have hsplit :
        (∫ ω,
            (A ω) ^ (4 : ℕ)
              + 4 * ((A ω) ^ (3 : ℕ) * (B ω) * (X ω))
              + 6 * ((A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) * (X ω) ^ (2 : ℕ))
              + 4 * ((A ω) * (B ω) ^ (3 : ℕ) * (X ω) ^ (3 : ℕ))
              + (B ω) ^ (4 : ℕ) * (X ω) ^ (4 : ℕ) ∂μ)
          =
        (∫ ω, (A ω) ^ (4 : ℕ) ∂μ)
          + (∫ ω, 4 * ((A ω) ^ (3 : ℕ) * (B ω) * (X ω)) ∂μ)
          + (∫ ω, 6 * ((A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) * (X ω) ^ (2 : ℕ)) ∂μ)
          + (∫ ω, 4 * ((A ω) * (B ω) ^ (3 : ℕ) * (X ω) ^ (3 : ℕ)) ∂μ)
          + (∫ ω, (B ω) ^ (4 : ℕ) * (X ω) ^ (4 : ℕ) ∂μ) := by
      exact integral_add_five (μ := μ)
        (f₁ := fun ω => (A ω) ^ (4 : ℕ))
        (f₂ := fun ω => 4 * ((A ω) ^ (3 : ℕ) * (B ω) * (X ω)))
        (f₃ := fun ω => 6 * ((A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) * (X ω) ^ (2 : ℕ)))
        (f₄ := fun ω => 4 * ((A ω) * (B ω) ^ (3 : ℕ) * (X ω) ^ (3 : ℕ)))
        (f₅ := fun ω => (B ω) ^ (4 : ℕ) * (X ω) ^ (4 : ℕ))
        hA4 hAX_int' hX2_int' hX3_int' hX4_int'
    rw [hsplit]
    have hconst₁ :
        (∫ ω, 4 * ((A ω) ^ (3 : ℕ) * (B ω) * (X ω)) ∂μ)
          =
        4 * (∫ ω, (A ω) ^ (3 : ℕ) * (B ω) * (X ω) ∂μ) := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        (MeasureTheory.integral_const_mul
          (r := (4 : ℝ)) (f := fun ω => (A ω) ^ (3 : ℕ) * (B ω) * (X ω)))
    have hconst₂ :
        (∫ ω, 6 * ((A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) * (X ω) ^ (2 : ℕ)) ∂μ)
          =
        6 * (∫ ω, (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) * (X ω) ^ (2 : ℕ) ∂μ) := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        (MeasureTheory.integral_const_mul
          (r := (6 : ℝ)) (f := fun ω => (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) * (X ω) ^ (2 : ℕ)))
    have hconst₃ :
        (∫ ω, 4 * ((A ω) * (B ω) ^ (3 : ℕ) * (X ω) ^ (3 : ℕ)) ∂μ)
          =
        4 * (∫ ω, (A ω) * (B ω) ^ (3 : ℕ) * (X ω) ^ (3 : ℕ) ∂μ) := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        (MeasureTheory.integral_const_mul
          (r := (4 : ℝ)) (f := fun ω => (A ω) * (B ω) ^ (3 : ℕ) * (X ω) ^ (3 : ℕ)))
    rw [hconst₁, hconst₂, hconst₃]
  have hmain :
      (∫ ω, (A ω + X ω * B ω) ^ (4 : ℕ) ∂μ)
        ≤
      (∫ ω, (A ω) ^ (4 : ℕ) ∂μ)
        + 6 * (∫ ω, (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) ∂μ)
        + (∫ ω, (X ω) ^ (4 : ℕ) * (B ω) ^ (4 : ℕ) ∂μ) := by
    have hmain_eq :
        (∫ ω, (A ω + X ω * B ω) ^ (4 : ℕ) ∂μ)
          =
        (∫ ω, (A ω) ^ (4 : ℕ) ∂μ)
          + 6 * (∫ ω, (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) ∂μ)
          + (∫ ω, (X ω) ^ (4 : ℕ) * (B ω) ^ (4 : ℕ) ∂μ) := by
      have hswapXB4 :
          (∫ ω, (B ω) ^ (4 : ℕ) * (X ω) ^ (4 : ℕ) ∂μ)
            =
          (∫ ω, (X ω) ^ (4 : ℕ) * (B ω) ^ (4 : ℕ) ∂μ) := by
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards with ω
        ring
      rw [h_int, hodd1, hodd3, hX2_term]
      rw [hswapXB4]
      ring
    exact le_of_eq hmain_eq
  calc
    (∫ ω, (A ω + X ω * B ω) ^ (4 : ℕ) ∂μ)
        ≤
      (∫ ω, (A ω) ^ (4 : ℕ) ∂μ)
        + 6 * (∫ ω, (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) ∂μ)
        + (∫ ω, (X ω) ^ (4 : ℕ) * (B ω) ^ (4 : ℕ) ∂μ) := hmain
    _ ≤
      (∫ ω, (A ω) ^ (4 : ℕ) ∂μ)
        + 6 * (∫ ω, (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) ∂μ)
        + 9 * (∫ ω, (B ω) ^ (4 : ℕ) ∂μ) := by
          have htail :
              (∫ ω, (X ω) ^ (4 : ℕ) * (B ω) ^ (4 : ℕ) ∂μ)
                ≤
              9 * (∫ ω, (B ω) ^ (4 : ℕ) ∂μ) := by
            have hB4_nonneg : 0 ≤ (∫ ω, (B ω) ^ (4 : ℕ) ∂μ) := by
              refine MeasureTheory.integral_nonneg ?_
              intro ω
              positivity
            have h39 :
                3 * (∫ ω, (B ω) ^ (4 : ℕ) ∂μ)
                  ≤
                9 * (∫ ω, (B ω) ^ (4 : ℕ) ∂μ) := by
              exact mul_le_mul_of_nonneg_right (by norm_num : (3 : ℝ) ≤ 9) hB4_nonneg
            exact le_trans hX4B4_le h39
          simpa [add_assoc, add_comm, add_left_comm] using
            (add_le_add_left htail
              ((∫ ω, (A ω) ^ (4 : ℕ) ∂μ) + 6 * (∫ ω, (A ω) ^ (2 : ℕ) * (B ω) ^ (2 : ℕ) ∂μ)))

/-! ### Support and second moments of the split `q = A + x_k B` -/

lemma supportedOn_polySplitAPoly_halfLegacy (q : MultilinearPoly n) (k : Fin n) (vars : Finset (Fin n))
    (hq : supportedOn (n := n) q (insert k vars)) :
    supportedOn (n := n) (PolySplitAsPoly.polySplitAPoly (n := n) q k) vars := by
  intro S hS
  by_cases hkS : k ∈ S
  · have : (PolySplitAsPoly.polySplitAPoly (n := n) q k).coeff S = 0 := by
      simp [PolySplitAsPoly.polySplitAPoly, hkS]
    exfalso
    exact hS this
  ·
    have hcoeff : (PolySplitAsPoly.polySplitAPoly (n := n) q k).coeff S = q.coeff S := by
      simp [PolySplitAsPoly.polySplitAPoly, hkS]
    have hqcoeff : q.coeff S ≠ 0 := by
      intro h0
      apply hS
      simp [h0]
    have hqS : S ⊆ insert k vars := hq S hqcoeff
    intro i hi
    have : i ∈ insert k vars := hqS hi
    have hik : i ≠ k := by
      intro hik
      subst hik
      exact hkS hi
    simpa [Finset.mem_insert, hik] using this

lemma supportedOn_polySplitBPoly_halfLegacy (q : MultilinearPoly n) (k : Fin n) (vars : Finset (Fin n))
    (hq : supportedOn (n := n) q (insert k vars)) :
    supportedOn (n := n) (PolySplitAsPoly.polySplitBPoly (n := n) q k) vars := by
  intro S hS
  by_cases hkS : k ∈ S
  · have : (PolySplitAsPoly.polySplitBPoly (n := n) q k).coeff S = 0 := by
      simp [PolySplitAsPoly.polySplitBPoly, hkS]
    exfalso
    exact hS this
  ·
    have hcoeff :
        (PolySplitAsPoly.polySplitBPoly (n := n) q k).coeff S = q.coeff (insert k S) := by
      simp [PolySplitAsPoly.polySplitBPoly, hkS]
    have hqcoeff : q.coeff (insert k S) ≠ 0 := by
      intro h0
      apply hS
      simp [h0]
    have hqS : insert k S ⊆ insert k vars := hq (insert k S) hqcoeff
    intro i hi
    have : i ∈ insert k vars := hqS (by
      have : i ∈ insert k S := by simp [hi]
      exact this)
    have hik : i ≠ k := by
      intro hik
      subst hik
      exact hkS hi
    simpa [Finset.mem_insert, hik] using this

lemma eval_split_halfLegacy (q : MultilinearPoly n) (k : Fin n) (x : Fin n → ℝ) :
    q.eval x
      =
    (PolySplitAsPoly.polySplitAPoly (n := n) q k).eval x + x k * (PolySplitAsPoly.polySplitBPoly (n := n) q k).eval x := by
  have h := Lindeberg.polySplit_eval (p := q) (k := k) (x := x)
  simpa [PolySplitAsPoly.polySplitAPoly_eval (n := n) q k x,
    PolySplitAsPoly.polySplitBPoly_eval (n := n) q k x] using h

lemma sum_coeff_sq_split_halfLegacy (q : MultilinearPoly n) (k : Fin n) :
    (∑ S : Finset (Fin n), (q.coeff S) ^ (2 : ℕ))
      =
    (∑ S : Finset (Fin n), ((PolySplitAsPoly.polySplitAPoly (n := n) q k).coeff S) ^ (2 : ℕ))
      +
    (∑ S : Finset (Fin n), ((PolySplitAsPoly.polySplitBPoly (n := n) q k).coeff S) ^ (2 : ℕ)) := by
  classical
  have hA :
      (∑ S : Finset (Fin n), ((PolySplitAsPoly.polySplitAPoly (n := n) q k).coeff S) ^ (2 : ℕ))
        =
      ∑ S ∈ (Finset.univ.filter fun S : Finset (Fin n) => k ∉ S), (q.coeff S) ^ (2 : ℕ) := by
    classical
    simp [PolySplitAsPoly.polySplitAPoly_coeff, Finset.sum_filter]
  have hB :
      (∑ S : Finset (Fin n), ((PolySplitAsPoly.polySplitBPoly (n := n) q k).coeff S) ^ (2 : ℕ))
        =
      ∑ S ∈ (Finset.univ.filter fun S : Finset (Fin n) => k ∉ S), (q.coeff (insert k S)) ^ (2 : ℕ) := by
    classical
    simp [PolySplitAsPoly.polySplitBPoly_coeff, Finset.sum_filter]
  have horig :
      (∑ S : Finset (Fin n), (q.coeff S) ^ (2 : ℕ))
        =
        (∑ S ∈ (Finset.univ.filter fun S : Finset (Fin n) => k ∉ S), (q.coeff S) ^ (2 : ℕ))
        +
      (∑ S ∈ (Finset.univ.filter fun S : Finset (Fin n) => k ∉ S), (q.coeff (insert k S)) ^ (2 : ℕ)) := by
    have hsplit :
        (∑ S : Finset (Fin n), (q.coeff S) ^ (2 : ℕ))
          =
        (∑ S ∈ (Finset.univ.filter fun S : Finset (Fin n) => k ∉ S), (q.coeff S) ^ (2 : ℕ))
          +
        (∑ S ∈ (Finset.univ.filter fun S : Finset (Fin n) => k ∈ S), (q.coeff S) ^ (2 : ℕ)) := by
      simpa [add_comm, add_left_comm, add_assoc] using
        (Finset.sum_filter_add_sum_filter_not
          (s := (Finset.univ : Finset (Finset (Fin n))))
          (p := fun S : Finset (Fin n) => k ∈ S)
          (f := fun S : Finset (Fin n) => (q.coeff S) ^ (2 : ℕ))).symm
    rw [hsplit]
    have hbij :
        (∑ S ∈ (Finset.univ.filter fun S : Finset (Fin n) => k ∈ S), (q.coeff S) ^ (2 : ℕ))
          =
        (∑ T ∈ (Finset.univ.filter fun T : Finset (Fin n) => k ∉ T), (q.coeff (insert k T)) ^ (2 : ℕ)) := by
      classical
      symm
      refine Finset.sum_bij' (fun T _ => insert k T) (fun S _ => S.erase k) ?_ ?_ ?_ ?_ ?_
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
        exact Finset.mem_insert_self k T
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
        exact Finset.notMem_erase k S
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
        exact Finset.erase_insert hT
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
        exact Finset.insert_erase hS
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
        simp only
    simp [hbij]
  rw [hA, hB]
  simp [horig]

lemma integral_eval_sq_split_replaceOn_half (q : MultilinearPoly n) (k : Fin n) (s : Finset (Fin n)) :
    (∫ ω : Ω n,
        (q.eval (fun i =>
          LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)) ^ (2 : ℕ)
        ∂(μΩ (n := n) (1 / 2 : ℝ)))
      =
    (∫ ω : Ω n,
        ((PolySplitAsPoly.polySplitAPoly (n := n) q k).eval (fun i =>
          LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)) ^ (2 : ℕ)
        ∂(μΩ (n := n) (1 / 2 : ℝ)))
      +
    (∫ ω : Ω n,
        ((PolySplitAsPoly.polySplitBPoly (n := n) q k).eval (fun i =>
          LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)) ^ (2 : ℕ)
        ∂(μΩ (n := n) (1 / 2 : ℝ))) := by
  have hq := integral_eval_sq_replaceOn_half_eq_sum_coeff_sq (n := n) q s
  have hA := integral_eval_sq_replaceOn_half_eq_sum_coeff_sq
    (n := n) (PolySplitAsPoly.polySplitAPoly (n := n) q k) s
  have hB := integral_eval_sq_replaceOn_half_eq_sum_coeff_sq
    (n := n) (PolySplitAsPoly.polySplitBPoly (n := n) q k) s
  have hsplit := sum_coeff_sq_split (n := n) q k
  linarith

lemma polySplitBPoly_eq_zero_of_hasDegreeAtMost_zero
    (q : MultilinearPoly n) (k : Fin n) (hdeg : q.hasDegreeAtMost 0) :
    PolySplitAsPoly.polySplitBPoly (n := n) q k = 0 := by
  ext S
  by_cases hkS : k ∈ S
  · simp [PolySplitAsPoly.polySplitBPoly_coeff, hkS]
  · have hcard : 0 < (insert k S).card := by
      exact Finset.card_pos.mpr (by simp)
    have hcoeff : q.coeff (insert k S) = 0 := hdeg (insert k S) hcard
    simp [PolySplitAsPoly.polySplitBPoly_coeff, hkS, hcoeff]

lemma eval_polySplitBPoly_eq_zero_of_hasDegreeAtMost_zero
    (q : MultilinearPoly n) (k : Fin n) (hdeg : q.hasDegreeAtMost 0) (x : Fin n → ℝ) :
    (PolySplitAsPoly.polySplitBPoly (n := n) q k).eval x = 0 := by
  have hzero := polySplitBPoly_eq_zero_of_hasDegreeAtMost_zero (n := n) q k hdeg
  rw [hzero]
  unfold MultilinearPoly.eval
  simp

lemma integral_eval_polySplitB_replaceOn_pow_two_eq_zero_of_hasDegreeAtMost_zero_halfLegacy
    (q : MultilinearPoly n) (k : Fin n) (hdeg : q.hasDegreeAtMost 0) (s : Finset (Fin n)) :
    (∫ ω : Ω n,
        ((PolySplitAsPoly.polySplitBPoly (n := n) q k).eval (fun i =>
          LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)) ^ (2 : ℕ)
        ∂(μΩ (n := n) (1 / 2 : ℝ))) = 0 := by
  have hfun :
      (fun ω : Ω n =>
        ((PolySplitAsPoly.polySplitBPoly (n := n) q k).eval (fun i =>
          LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)) ^ (2 : ℕ))
        = fun _ : Ω n => (0 : ℝ) := by
    funext ω
    have hω :=
      eval_polySplitBPoly_eq_zero_of_hasDegreeAtMost_zero (n := n) q k hdeg
        (fun i => LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)
    have hω' :
        ((PolySplitAsPoly.polySplitBPoly (n := n) q k).eval (fun i =>
          LindebergTelescope.replaceOn (n := n) (X n (2⁻¹ : ℝ)) (Y n) s i ω)) = 0 := by
      simpa [one_div] using hω
    simpa [one_div] using congrArg (fun t : ℝ => t ^ (2 : ℕ)) hω'
  rw [hfun]
  simp

lemma integral_eval_polySplitB_replaceOn_pow_four_eq_zero_of_hasDegreeAtMost_zero_halfLegacy
    (q : MultilinearPoly n) (k : Fin n) (hdeg : q.hasDegreeAtMost 0) (s : Finset (Fin n)) :
    (∫ ω : Ω n,
        ((PolySplitAsPoly.polySplitBPoly (n := n) q k).eval (fun i =>
          LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)) ^ (4 : ℕ)
        ∂(μΩ (n := n) (1 / 2 : ℝ))) = 0 := by
  have hfun :
      (fun ω : Ω n =>
        ((PolySplitAsPoly.polySplitBPoly (n := n) q k).eval (fun i =>
          LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)) ^ (4 : ℕ))
        = fun _ : Ω n => (0 : ℝ) := by
    funext ω
    have hω :=
      eval_polySplitBPoly_eq_zero_of_hasDegreeAtMost_zero (n := n) q k hdeg
        (fun i => LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)
    have hω' :
        ((PolySplitAsPoly.polySplitBPoly (n := n) q k).eval (fun i =>
          LindebergTelescope.replaceOn (n := n) (X n (2⁻¹ : ℝ)) (Y n) s i ω)) = 0 := by
      simpa [one_div] using hω
    simpa [one_div] using congrArg (fun t : ℝ => t ^ (4 : ℕ)) hω'
  rw [hfun]
  simp

lemma coeff_eq_zero_of_supportedOn_empty_halfLegacy (q : MultilinearPoly n)
    (hsup : supportedOn (n := n) q ∅) :
    ∀ S : Finset (Fin n), S ≠ ∅ → q.coeff S = 0 := by
  intro S hS
  by_contra hne
  have hsub : S ⊆ (∅ : Finset (Fin n)) := hsup S hne
  have hSe : S = ∅ := (Finset.subset_empty).1 hsub
  exact hS hSe

lemma eval_replaceOn_half_eq_const_of_supportedOn_empty
    (s : Finset (Fin n)) (q : MultilinearPoly n)
    (hsup : supportedOn (n := n) q ∅) :
    (fun ω : Ω n =>
        q.eval (fun i =>
          LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω))
      =
    fun _ : Ω n => q.coeff ∅ := by
  funext ω
  unfold MultilinearPoly.eval
  have hcoeff0 := coeff_eq_zero_of_supportedOn_empty (n := n) q hsup
  have :
      (∑ S' : Finset (Fin n), q.coeff S' * ∏ i ∈ S', (fun i =>
          LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω) i)
        =
      q.coeff ∅ * (∏ i ∈ (∅ : Finset (Fin n)), (fun i =>
          LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω) i) := by
    refine (Finset.sum_eq_single ∅ ?_ ?_).trans ?_
    · intro T hT hTne
      have : q.coeff T = 0 := hcoeff0 T (by simpa using hTne)
      simp [this]
    · intro hmem
      simp at hmem
    · simp
  simpa using this

lemma integral_eval_replaceOn_half_pow_eq_coeff_empty_pow
    (s : Finset (Fin n)) (q : MultilinearPoly n)
    (hsup : supportedOn (n := n) q ∅) (m : ℕ) :
    (∫ ω : Ω n,
        (q.eval (fun i =>
          LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)) ^ m
        ∂(μΩ (n := n) (1 / 2 : ℝ)))
      =
    (q.coeff ∅) ^ m := by
  have : MeasureTheory.IsProbabilityMeasure (μΩ (n := n) (1 / 2 : ℝ)) := by
    simpa [μΩ] using
      (μ_isProbabilityMeasure (n := n) (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  have heval :
      (fun ω : Ω n =>
        q.eval (fun i =>
          LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω))
        =
      fun _ : Ω n => q.coeff ∅ :=
    eval_replaceOn_half_eq_const_of_supportedOn_empty (n := n) s q hsup
  have hcongr :
      (∫ ω : Ω n,
          (q.eval (fun i =>
            LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)) ^ m
          ∂(μΩ (n := n) (1 / 2 : ℝ)))
        =
      (∫ ω : Ω n, ((q.coeff ∅) ^ m) ∂(μΩ (n := n) (1 / 2 : ℝ))) := by
    have heval' :
        (fun ω : Ω n =>
          q.eval (fun i =>
            LindebergTelescope.replaceOn (n := n) (X n (2⁻¹ : ℝ)) (Y n) s i ω))
          =
        fun _ : Ω n => q.coeff ∅ := by
      simpa [one_div] using heval
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards with ω
    have hω := congrFun heval' ω
    simpa [one_div] using congrArg (fun t : ℝ => t ^ m) hω
  rw [hcongr]
  exact integral_const_pow_eq (μ := μΩ (n := n) (1 / 2 : ℝ)) (c := q.coeff ∅) (m := m)

lemma coeff_empty_pow4_le_pow9_mul_coeff_empty_pow2sq (d : ℕ) (c : ℝ) :
    c ^ (4 : ℕ) ≤ (9 : ℝ) ^ d * (c ^ (2 : ℕ)) ^ (2 : ℕ) := by
  have hpow : (c ^ (2 : ℕ)) ^ (2 : ℕ) = c ^ (4 : ℕ) := by ring_nf
  have h9 : (1 : ℝ) ≤ (9 : ℝ) ^ d := by
    have : (1 : ℝ) ≤ (9 : ℝ) := by norm_num
    exact one_le_pow₀ this
  have hc4 : 0 ≤ c ^ (4 : ℕ) := by positivity
  have hmul : c ^ (4 : ℕ) ≤ (9 : ℝ) ^ d * c ^ (4 : ℕ) := by
    have := mul_le_mul_of_nonneg_right h9 hc4
    simpa [one_mul, mul_assoc, mul_left_comm, mul_comm] using this
  simpa [hpow, mul_assoc, mul_left_comm, mul_comm] using hmul

lemma integral_eval_replaceOn_pow_four_le_pow9_degree_mul_sq_integral_eval_replaceOn_pow_two_base
    (s : Finset (Fin n)) (d : ℕ) (q : MultilinearPoly n)
    (hsup : supportedOn (n := n) q ∅) :
    (∫ ω : Ω n,
        (q.eval (fun i =>
          LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)) ^ (4 : ℕ)
        ∂(μΩ (n := n) (1 / 2 : ℝ)))
      ≤
    ((9 : ℝ) ^ d) *
      (∫ ω : Ω n,
          (q.eval (fun i =>
            LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)) ^ (2 : ℕ)
          ∂(μΩ (n := n) (1 / 2 : ℝ))) ^ (2 : ℕ) := by
  have hL4 :
      (∫ ω : Ω n,
          (q.eval (fun i =>
            LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)) ^ (4 : ℕ)
          ∂(μΩ (n := n) (1 / 2 : ℝ)))
        =
      (q.coeff ∅) ^ (4 : ℕ) :=
    integral_eval_replaceOn_half_pow_eq_coeff_empty_pow (n := n) s q hsup 4
  have hL2 :
      (∫ ω : Ω n,
          (q.eval (fun i =>
            LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)) ^ (2 : ℕ)
          ∂(μΩ (n := n) (1 / 2 : ℝ)))
        =
      (q.coeff ∅) ^ (2 : ℕ) :=
    integral_eval_replaceOn_half_pow_eq_coeff_empty_pow (n := n) s q hsup 2
  rw [hL4, hL2]
  exact coeff_empty_pow4_le_pow9_mul_coeff_empty_pow2sq d (q.coeff ∅)

lemma measurable_replaceOn_half (s : Finset (Fin n)) (i : Fin n) :
    Measurable (fun ω : Ω n =>
      LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω) := by
  by_cases hi : i ∈ s
  ·
    have hcoord : Measurable (fun ω : Ω n => (ω i).2) := by
      simpa [Function.comp_def] using (measurable_snd.comp (measurable_pi_apply i))
    simpa [LindebergTelescope.replaceOn, hi, Y] using hcoord
  ·
    have hstd : Measurable (stdBool (1 / 2 : ℝ)) := by
      exact measurable_of_finite (stdBool (1 / 2 : ℝ))
    have hfst : Measurable (fun ω : Ω n => (ω i).1) := by
      simpa [Function.comp_def] using (measurable_fst.comp (measurable_pi_apply i))
    have hcoord : Measurable (fun ω : Ω n => stdBool (1 / 2 : ℝ) (ω i).1) :=
      hstd.comp hfst
    simpa [LindebergTelescope.replaceOn, hi, X, Y] using hcoord

lemma aestronglyMeasurable_eval_replaceOn_half (s : Finset (Fin n)) (q : MultilinearPoly n) :
    MeasureTheory.AEStronglyMeasurable
      (fun ω : Ω n =>
        q.eval (fun i =>
          LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω))
      (μΩ (n := n) (1 / 2 : ℝ)) := by
  have hEval : Measurable (fun z : Fin n → ℝ => q.eval z) := by
    unfold MultilinearPoly.eval
    fun_prop
  have hZ_meas : Measurable (fun ω : Ω n => fun i : Fin n =>
      LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω) := by
    refine measurable_pi_iff.2 ?_
    intro i
    simpa using measurable_replaceOn_half (n := n) s i
  have : Measurable (fun ω : Ω n =>
      q.eval (fun i =>
        LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)) := by
    exact hEval.comp hZ_meas
  exact this.aestronglyMeasurable

lemma integral_sq_nonneg
    {α : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
    (f : α → ℝ) :
    0 ≤ (∫ x, (f x) ^ (2 : ℕ) ∂μ) := by
  refine MeasureTheory.integral_nonneg ?_
  intro x
  positivity

lemma pow9_eq_pow3_sq (m : ℕ) :
    (9 : ℝ) ^ m = ((3 : ℝ) ^ m) ^ (2 : ℕ) := by
  calc
    (9 : ℝ) ^ m = ((3 : ℝ) ^ (2 : ℕ)) ^ m := by norm_num
    _ = (3 : ℝ) ^ (2 * m) := by simp [pow_mul]
    _ = (3 : ℝ) ^ (m * 2) := by simp [Nat.mul_comm]
    _ = ((3 : ℝ) ^ m) ^ (2 : ℕ) := by simp [pow_mul]

lemma pow9_pred_eq_pow3_sq_pred (d : ℕ) :
    (9 : ℝ) ^ (Nat.pred d) = ((3 : ℝ) ^ (Nat.pred d)) ^ (2 : ℕ) := by
  simpa using pow9_eq_pow3_sq (m := Nat.pred d)

lemma integral_a2b2_le_sqrt_a4_mul_sqrt_b4
    {α : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
    [MeasureTheory.IsFiniteMeasure μ]
    (a b : α → ℝ)
    (ha_meas : MeasureTheory.AEStronglyMeasurable a μ)
    (hb_meas : MeasureTheory.AEStronglyMeasurable b μ)
    (ha4_int : MeasureTheory.Integrable (fun x => (a x) ^ (4 : ℕ)) μ)
    (hb4_int : MeasureTheory.Integrable (fun x => (b x) ^ (4 : ℕ)) μ) :
    (∫ x, (a x) ^ (2 : ℕ) * (b x) ^ (2 : ℕ) ∂μ)
      ≤
    Real.sqrt (∫ x, (a x) ^ (4 : ℕ) ∂μ) * Real.sqrt (∫ x, (b x) ^ (4 : ℕ) ∂μ) := by
  have hf_meas :
      MeasureTheory.AEStronglyMeasurable (fun x => (a x) ^ (2 : ℕ)) μ := by
    simpa [Pi.pow_def] using (ha_meas.pow 2)
  have hg_meas :
      MeasureTheory.AEStronglyMeasurable (fun x => (b x) ^ (2 : ℕ)) μ := by
    simpa [Pi.pow_def] using (hb_meas.pow 2)
  have hf_sq :
      MeasureTheory.Integrable (fun x => ((a x) ^ (2 : ℕ)) ^ (2 : ℕ)) μ := by
    convert ha4_int using 1 with x
    ring_nf
  have hg_sq :
      MeasureTheory.Integrable (fun x => ((b x) ^ (2 : ℕ)) ^ (2 : ℕ)) μ := by
    convert hb4_int using 1 with x
    ring_nf
  have hcs0 :=
    integral_abs_mul_le_sqrt_mul_sqrt_local'
      (μ := μ) (f := fun x => (a x) ^ (2 : ℕ)) (g := fun x => (b x) ^ (2 : ℕ))
      hf_meas hg_meas hf_sq hg_sq
  have habs :
      (∫ x, |(a x) ^ (2 : ℕ)| * |(b x) ^ (2 : ℕ)| ∂μ)
        =
      (∫ x, (a x) ^ (2 : ℕ) * (b x) ^ (2 : ℕ) ∂μ) := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards with x
    have ha0 : 0 ≤ (a x) ^ (2 : ℕ) := by positivity
    have hb0 : 0 ≤ (b x) ^ (2 : ℕ) := by positivity
    simp [abs_of_nonneg ha0, abs_of_nonneg hb0]
  have hsqA :
      (∫ x, |(a x) ^ (2 : ℕ)| ^ (2 : ℕ) ∂μ) = ∫ x, (a x) ^ (4 : ℕ) ∂μ := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards with x
    calc
      |(a x) ^ (2 : ℕ)| ^ (2 : ℕ) = ((a x) ^ (2 : ℕ)) ^ (2 : ℕ) := by
        simp
      _ = (a x) ^ (4 : ℕ) := by ring_nf
  have hsqB :
      (∫ x, |(b x) ^ (2 : ℕ)| ^ (2 : ℕ) ∂μ) = ∫ x, (b x) ^ (4 : ℕ) ∂μ := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards with x
    calc
      |(b x) ^ (2 : ℕ)| ^ (2 : ℕ) = ((b x) ^ (2 : ℕ)) ^ (2 : ℕ) := by
        simp
      _ = (b x) ^ (4 : ℕ) := by ring_nf
  have hcs1 :
      (∫ x, |(a x) ^ (2 : ℕ)| * |(b x) ^ (2 : ℕ)| ∂μ)
        ≤
      Real.sqrt (∫ x, |(a x) ^ (2 : ℕ)| ^ (2 : ℕ) ∂μ) *
        Real.sqrt (∫ x, |(b x) ^ (2 : ℕ)| ^ (2 : ℕ) ∂μ) := by
    simpa using hcs0
  calc
    (∫ x, (a x) ^ (2 : ℕ) * (b x) ^ (2 : ℕ) ∂μ)
        = (∫ x, |(a x) ^ (2 : ℕ)| * |(b x) ^ (2 : ℕ)| ∂μ) := by simp only [abs_pow, sq_abs]
    _ ≤ Real.sqrt (∫ x, |(a x) ^ (2 : ℕ)| ^ (2 : ℕ) ∂μ) *
          Real.sqrt (∫ x, |(b x) ^ (2 : ℕ)| ^ (2 : ℕ) ∂μ) := hcs1
    _ = Real.sqrt (∫ x, (a x) ^ (4 : ℕ) ∂μ) * Real.sqrt (∫ x, (b x) ^ (4 : ℕ) ∂μ) := by
          rw [hsqA, hsqB]

lemma sqrt_bound_of_fourth_le_nine_pow_mul_sq
    {α : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
    (m : ℕ) (f : α → ℝ)
    (h4 : (∫ x, (f x) ^ (4 : ℕ) ∂μ)
      ≤ ((9 : ℝ) ^ m) * (∫ x, (f x) ^ (2 : ℕ) ∂μ) ^ (2 : ℕ)) :
    Real.sqrt (∫ x, (f x) ^ (4 : ℕ) ∂μ)
      ≤
    (3 : ℝ) ^ m * (∫ x, (f x) ^ (2 : ℕ) ∂μ) := by
  have hI2_nonneg : 0 ≤ (∫ x, (f x) ^ (2 : ℕ) ∂μ) := integral_sq_nonneg (μ := μ) f
  have hnonneg :
      0 ≤ (3 : ℝ) ^ m * (∫ x, (f x) ^ (2 : ℕ) ∂μ) := by
    exact mul_nonneg (by positivity) hI2_nonneg
  have hsq :
      (∫ x, (f x) ^ (4 : ℕ) ∂μ)
        ≤
      ((3 : ℝ) ^ m * (∫ x, (f x) ^ (2 : ℕ) ∂μ)) ^ (2 : ℕ) := by
    calc
      (∫ x, (f x) ^ (4 : ℕ) ∂μ)
          ≤ ((9 : ℝ) ^ m) * (∫ x, (f x) ^ (2 : ℕ) ∂μ) ^ (2 : ℕ) := h4
      _ = (((3 : ℝ) ^ m) ^ (2 : ℕ)) * (∫ x, (f x) ^ (2 : ℕ) ∂μ) ^ (2 : ℕ) := by
            simp [pow9_eq_pow3_sq]
      _ = ((3 : ℝ) ^ m * (∫ x, (f x) ^ (2 : ℕ) ∂μ)) ^ (2 : ℕ) := by
            ring
  exact sqrt_le_of_sq_le hnonneg (by simpa [pow_two] using hsq)

/-! ### The `2 → 4` inequality by induction on the support -/

/-- The `2 → 4` inequality at stage `s` at `p = 1/2`, for polynomials supported on a variable set
`vars`: if `q` is supported on `vars` and has degree at most `d`, then
`∫ q(replaceOn X Y s)⁴ ≤ 9^d · (∫ q(replaceOn X Y s)²)²`. Proved by induction on `vars`. -/
theorem integral_eval_replaceOn_pow_four_le_pow9_degree_mul_sq_integral_eval_replaceOn_pow_two_aux
    {n : ℕ} (s : Finset (Fin n)) :
    ∀ (vars : Finset (Fin n)),
      ∀ (d : ℕ) (q : MultilinearPoly n),
        supportedOn (n := n) q vars →
        q.hasDegreeAtMost d →
        (∫ ω : Ω n,
            (q.eval (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)) ^ (4 : ℕ)
            ∂(μΩ (n := n) (1 / 2 : ℝ)))
          ≤
        ((9 : ℝ) ^ d) *
          (∫ ω : Ω n,
              (q.eval (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)) ^ (2 : ℕ)
              ∂(μΩ (n := n) (1 / 2 : ℝ))) ^ (2 : ℕ) := by
  classical
  intro vars
  refine vars.induction_on ?h0 ?hstep
  · intro d q hsup hdeg
    exact
      integral_eval_replaceOn_pow_four_le_pow9_degree_mul_sq_integral_eval_replaceOn_pow_two_base
        (n := n) (s := s) d q hsup
  · intro k vars hk_not_mem IH d q hsup hdeg
    -- Split `q` along coordinate `k`.
    let A : MultilinearPoly n := PolySplitAsPoly.polySplitAPoly (n := n) q k
    let B : MultilinearPoly n := PolySplitAsPoly.polySplitBPoly (n := n) q k
    have hsupA : supportedOn (n := n) A vars := by
      simpa [A] using supportedOn_polySplitAPoly (n := n) q k vars hsup
    have hsupB : supportedOn (n := n) B vars := by
      simpa [B] using supportedOn_polySplitBPoly (n := n) q k vars hsup
    have hdegA : A.hasDegreeAtMost d := by
      simpa [A] using PolySplitAsPoly.hasDegreeAtMost_polySplitAPoly (n := n) q k hdeg
    have hdegB : B.hasDegreeAtMost (Nat.pred d) := by
      simpa [B] using PolySplitAsPoly.hasDegreeAtMost_polySplitBPoly_pred (n := n) q k hdeg
    have hA4 := IH d A hsupA hdegA
    have hB4 := IH (Nat.pred d) B hsupB hdegB
    -- Define the stage coordinate and split evaluations.
    let Z : Fin n → Ω n → ℝ :=
      fun i ω => LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω
    let a : Ω n → ℝ := fun ω => A.eval (fun i => Z i ω)
    let b : Ω n → ℝ := fun ω => B.eval (fun i => Z i ω)
    let x : Ω n → ℝ := fun ω => Z k ω
    have hsplit_eval : ∀ ω : Ω n,
        q.eval (fun i => Z i ω) = a ω + x ω * b ω := by
      intro ω
      have := eval_split (n := n) q k (fun i => Z i ω)
      simpa [A, B, a, b, x, Z, mul_assoc, add_assoc, add_left_comm, add_comm] using this
    -- Independence between `x` and `(a,b)`.
    have hind :
        IndepFun x (fun ω : Ω n => (Lindeberg.polySplitA q k (fun i => Z i ω),
          Lindeberg.polySplitB q k (fun i => Z i ω))) (μΩ (n := n) (1 / 2 : ℝ)) := by
      by_cases hks : k ∈ s
      ·
        have hx : x = fun ω : Ω n => (ω k).2 := by
          funext ω
          simp [x, Z, LindebergTelescope.replaceOn, hks, Y]
        have h :=
          indep_gaussCoord_polySplits (n := n) (p0 := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
            q k s
        simpa [x, Z, hx] using h
      ·
        have h :=
          indep_replaceOn_coord_polySplits (n := n) (p0 := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
            q k s hks
        simpa [x, Z] using h
    have hab :
        (fun ω : Ω n => (a ω, b ω)) =
          fun ω : Ω n =>
            (Lindeberg.polySplitA q k (fun i => Z i ω),
             Lindeberg.polySplitB q k (fun i => Z i ω)) := by
      funext ω
      have hAeval :
          A.eval (fun i => Z i ω) = Lindeberg.polySplitA q k (fun i => Z i ω) := by
        simpa [A] using PolySplitAsPoly.polySplitAPoly_eval (n := n) q k (fun i => Z i ω)
      have hBeval :
          B.eval (fun i => Z i ω) = Lindeberg.polySplitB q k (fun i => Z i ω) := by
        simpa [B] using PolySplitAsPoly.polySplitBPoly_eval (n := n) q k (fun i => Z i ω)
      exact Prod.ext hAeval hBeval
    have hind' : IndepFun x (fun ω : Ω n => (a ω, b ω)) (μΩ (n := n) (1 / 2 : ℝ)) := by
      simpa [hab] using hind
    -- Moments for `x`.
    have hX1 : (∫ ω : Ω n, x ω ∂(μΩ (n := n) (1 / 2 : ℝ))) = 0 := by
      simpa [x, Z] using
        (integral_replaceOn_coord_eq_zero_half (n := n) (s := s) (i := k))
    have hX2 : (∫ ω : Ω n, (x ω) ^ (2 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ))) = 1 := by
      simpa [x, Z] using
        (integral_replaceOn_coord_sq_eq_one_half (n := n) (s := s) (i := k))
    have hX3 : (∫ ω : Ω n, (x ω) ^ (3 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ))) = 0 := by
      simpa [x, Z] using integral_replaceOn_pow_three_eq_zero_half (n := n) (s := s) k
    have hX4 : (∫ ω : Ω n, (x ω) ^ (4 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ))) ≤ (3 : ℝ) := by
      simpa [x, Z] using integral_replaceOn_pow_four_le_three_half (n := n) (s := s) k
    have hmeas_replaceOn (i : Fin n) :
        Measurable (fun ω : Ω n =>
          LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω) :=
      measurable_replaceOn_half (n := n) s i
    have hx_meas : MeasureTheory.AEStronglyMeasurable x (μΩ (n := n) (1 / 2 : ℝ)) := by
      have : Measurable x := by
        simpa [x, Z] using hmeas_replaceOn k
      exact this.aestronglyMeasurable
    have ha_meas : MeasureTheory.AEStronglyMeasurable a (μΩ (n := n) (1 / 2 : ℝ)) := by
      simpa [a, Z] using aestronglyMeasurable_eval_replaceOn_half (n := n) s A
    have hb_meas : MeasureTheory.AEStronglyMeasurable b (μΩ (n := n) (1 / 2 : ℝ)) := by
      simpa [b, Z] using aestronglyMeasurable_eval_replaceOn_half (n := n) s B
    -- Use the one-coordinate bound to get an `L4` recurrence.
    have hstep4 :
        (∫ ω : Ω n, (q.eval (fun i => Z i ω)) ^ (4 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ)))
          ≤
        (∫ ω : Ω n, (a ω) ^ (4 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ)))
          + 6 * (∫ ω : Ω n, (a ω) ^ (2 : ℕ) * (b ω) ^ (2 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ)))
          + 9 * (∫ ω : Ω n, (b ω) ^ (4 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ))) := by
      -- Integrability of `a⁴`, `b⁴` and `a²b²`.
      have ha4_int : MeasureTheory.Integrable (fun ω : Ω n => (a ω) ^ (4 : ℕ)) (μΩ (n := n) (1 / 2 : ℝ)) := by
        have hhalf : (1 / 2 : ℝ) = half := by
          norm_num [half]
        -- `a` is an evaluation at `replaceOn`; use the general eval-integrability lemma.
        simpa [a, Z, μΩ, hhalf] using
          (integrable_eval_replaceOn_pow_four_half (n := n) (s := s) (q := A))
      have hb4_int : MeasureTheory.Integrable (fun ω : Ω n => (b ω) ^ (4 : ℕ)) (μΩ (n := n) (1 / 2 : ℝ)) := by
        have hhalf : (1 / 2 : ℝ) = half := by
          norm_num [half]
        simpa [b, Z, μΩ, hhalf] using
          (integrable_eval_replaceOn_pow_four_half (n := n) (s := s) (q := B))
      have ha2b2_int :
          MeasureTheory.Integrable (fun ω : Ω n => (a ω) ^ (2 : ℕ) * (b ω) ^ (2 : ℕ)) (μΩ (n := n) (1 / 2 : ℝ)) := by
        classical
        have : MeasureTheory.IsProbabilityMeasure (μΩ (n := n) (1 / 2 : ℝ)) := by
          simpa [μΩ] using (μ_isProbabilityMeasure (n := n) (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
        have : MeasureTheory.IsFiniteMeasure (μΩ (n := n) (1 / 2 : ℝ)) :=
          MeasureTheory.isFiniteMeasure_of_isProbabilityMeasure (μΩ (n := n) (1 / 2 : ℝ))
        -- Cauchy–Schwarz with `f = a²` and `g = b²`, whose squares are `a⁴` and `b⁴`.
        have hf_meas :
            MeasureTheory.AEStronglyMeasurable (fun ω : Ω n => (a ω) ^ (2 : ℕ)) (μΩ (n := n) (1 / 2 : ℝ)) := by
          simpa [Pi.pow_def] using (ha_meas.pow 2)
        have hg_meas :
            MeasureTheory.AEStronglyMeasurable (fun ω : Ω n => (b ω) ^ (2 : ℕ)) (μΩ (n := n) (1 / 2 : ℝ)) := by
          simpa [Pi.pow_def] using (hb_meas.pow 2)
        have hf_sq :
            MeasureTheory.Integrable (fun ω : Ω n => ((a ω) ^ (2 : ℕ)) ^ (2 : ℕ)) (μΩ (n := n) (1 / 2 : ℝ)) := by
          convert ha4_int using 1 with ω
          ring_nf
        have hg_sq :
            MeasureTheory.Integrable (fun ω : Ω n => ((b ω) ^ (2 : ℕ)) ^ (2 : ℕ)) (μΩ (n := n) (1 / 2 : ℝ)) := by
          convert hb4_int using 1 with ω
          ring_nf
        simpa [mul_assoc] using
          (MeasureTheory.integrable_mul_of_integrable_sq (μ := (μΩ (n := n) (1 / 2 : ℝ)))
            hf_meas hg_meas hf_sq hg_sq)
      have hB4_int : MeasureTheory.Integrable (fun ω : Ω n => (b ω) ^ (4 : ℕ)) (μΩ (n := n) (1 / 2 : ℝ)) := hb4_int
      have hLHS :
          (∫ ω : Ω n, (q.eval (fun i => Z i ω)) ^ (4 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ)))
            =
          (∫ ω : Ω n, (a ω + x ω * b ω) ^ (4 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ))) := by
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards with ω
        rw [hsplit_eval ω]
      rw [hLHS]
      have hx4_int : MeasureTheory.Integrable (fun ω : Ω n => (x ω) ^ (4 : ℕ)) (μΩ (n := n) (1 / 2 : ℝ)) := by
        have hx_abs4_int :
            MeasureTheory.Integrable
              (fun ω : Ω n =>
                |LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s k ω| ^ (4 : ℕ))
              (μΩ (n := n) (1 / 2 : ℝ)) := by
          simpa [μΩ, half] using
            (integrable_abs_pow_replaceOn_coord_half (n := n) (s := s) (k := k) (m := 4))
        refine hx_abs4_int.congr ?_
        filter_upwards with ω
        simp [x, Z, abs_pow_four_eq_pow_four]
      have : MeasureTheory.IsProbabilityMeasure (μΩ (n := n) (1 / 2 : ℝ)) := by
        simpa [μΩ] using (μ_isProbabilityMeasure (n := n) (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
      have : MeasureTheory.IsFiniteMeasure (μΩ (n := n) (1 / 2 : ℝ)) :=
        MeasureTheory.isFiniteMeasure_of_isProbabilityMeasure (μΩ (n := n) (1 / 2 : ℝ))
      exact integral_add_mul_pow_four_le (μ := (μΩ (n := n) (1 / 2 : ℝ)))
        (A := a) (B := b) (X := x)
        hind' hx_meas ha_meas hb_meas hX1 hX2 hX3 hX4 hx4_int ha4_int ha2b2_int hB4_int
    -- Apply the induction hypotheses to `A` and `B`, and Cauchy–Schwarz to the cross term.
    have hA4' :
        (∫ ω : Ω n, (a ω) ^ (4 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ)))
          ≤
        ((9 : ℝ) ^ d) *
          (∫ ω : Ω n, (a ω) ^ (2 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ))) ^ (2 : ℕ) := by
      simpa [a, Z] using hA4
    have hB4' :
        (∫ ω : Ω n, (b ω) ^ (4 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ)))
          ≤
        ((9 : ℝ) ^ (Nat.pred d)) *
          (∫ ω : Ω n, (b ω) ^ (2 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ))) ^ (2 : ℕ) := by
      simpa [b, Z] using hB4
    have ha4_int2 : MeasureTheory.Integrable (fun ω : Ω n => (a ω) ^ (4 : ℕ)) (μΩ (n := n) (1 / 2 : ℝ)) := by
      have hhalf : (1 / 2 : ℝ) = half := by norm_num [half]
      simpa [a, Z, μΩ, hhalf] using
        (integrable_eval_replaceOn_pow_four_half (n := n) (s := s) (q := A))
    have hb4_int2 : MeasureTheory.Integrable (fun ω : Ω n => (b ω) ^ (4 : ℕ)) (μΩ (n := n) (1 / 2 : ℝ)) := by
      have hhalf : (1 / 2 : ℝ) = half := by norm_num [half]
      simpa [b, Z, μΩ, hhalf] using
        (integrable_eval_replaceOn_pow_four_half (n := n) (s := s) (q := B))
    have : MeasureTheory.IsProbabilityMeasure (μΩ (n := n) (1 / 2 : ℝ)) := by
      simpa [μΩ] using (μ_isProbabilityMeasure (n := n) (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    have : MeasureTheory.IsFiniteMeasure (μΩ (n := n) (1 / 2 : ℝ)) :=
      MeasureTheory.isFiniteMeasure_of_isProbabilityMeasure (μΩ (n := n) (1 / 2 : ℝ))
    -- C-S: `∫ a^2 b^2 ≤ sqrt(∫ a^4) * sqrt(∫ b^4)`.
    have hcs :
        (∫ ω : Ω n, (a ω) ^ (2 : ℕ) * (b ω) ^ (2 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ)))
          ≤
        Real.sqrt (∫ ω : Ω n, (a ω) ^ (4 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ))) *
          Real.sqrt (∫ ω : Ω n, (b ω) ^ (4 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ))) :=
      integral_a2b2_le_sqrt_a4_mul_sqrt_b4
        (μ := (μΩ (n := n) (1 / 2 : ℝ))) a b ha_meas hb_meas ha4_int2 hb4_int2
    -- Convert `hA4'` and `hB4'` into sqrt bounds.
    have hI2A_nonneg :
        0 ≤ (∫ ω : Ω n, (a ω) ^ (2 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ))) :=
      integral_sq_nonneg (μ := (μΩ (n := n) (1 / 2 : ℝ))) a
    have hI2B_nonneg :
        0 ≤ (∫ ω : Ω n, (b ω) ^ (2 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ))) :=
      integral_sq_nonneg (μ := (μΩ (n := n) (1 / 2 : ℝ))) b
    have hsqrtA :
        Real.sqrt (∫ ω : Ω n, (a ω) ^ (4 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ)))
          ≤
        (3 : ℝ) ^ d * (∫ ω : Ω n, (a ω) ^ (2 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ))) :=
      sqrt_bound_of_fourth_le_nine_pow_mul_sq
        (μ := (μΩ (n := n) (1 / 2 : ℝ))) d a hA4'
    have hsqrtB :
        Real.sqrt (∫ ω : Ω n, (b ω) ^ (4 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ)))
          ≤
        (3 : ℝ) ^ (Nat.pred d) * (∫ ω : Ω n, (b ω) ^ (2 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ))) :=
      sqrt_bound_of_fourth_le_nine_pow_mul_sq
        (μ := (μΩ (n := n) (1 / 2 : ℝ))) (Nat.pred d) b hB4'
    have hI2_split :
        (∫ ω : Ω n, (q.eval (fun i => Z i ω)) ^ (2 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ)))
          =
        (∫ ω : Ω n, (a ω) ^ (2 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ)))
          +
        (∫ ω : Ω n, (b ω) ^ (2 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ))) := by
      have hsplit :=
        integral_eval_sq_split_replaceOn_half (n := n) q k s
      simpa [a, b, Z, A, B] using hsplit
    -- Combine the `L⁴` recurrence with the induction hypotheses; for `d = 0`, `B = 0`.
    have hmain :
        (∫ ω : Ω n, (q.eval (fun i => Z i ω)) ^ (4 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ)))
          ≤
        ((9 : ℝ) ^ d) *
          ((∫ ω : Ω n, (q.eval (fun i => Z i ω)) ^ (2 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ))) ^ (2 : ℕ)) := by
      cases d with
      | zero =>
          have hb2_zero :
              (∫ ω : Ω n, (b ω) ^ (2 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ))) = 0 := by
            simpa [b, B, Z] using
              integral_eval_polySplitB_replaceOn_pow_two_eq_zero_of_hasDegreeAtMost_zero_halfLegacy
                (n := n) (q := q) (k := k) hdeg s
          have hb4_zero :
              (∫ ω : Ω n, (b ω) ^ (4 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ))) = 0 := by
            simpa [b, B, Z] using
              integral_eval_polySplitB_replaceOn_pow_four_eq_zero_of_hasDegreeAtMost_zero_halfLegacy
                (n := n) (q := q) (k := k) hdeg s
          have hb_point : ∀ ω : Ω n, b ω = 0 := by
            intro ω
            dsimp [b, B, Z]
            exact eval_polySplitBPoly_eq_zero_of_hasDegreeAtMost_zero (n := n) q k hdeg
              (fun i => LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)
          have hcross_zero :
              (∫ ω : Ω n, (a ω) ^ (2 : ℕ) * (b ω) ^ (2 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ))) = 0 := by
            have hfun :
                (fun ω : Ω n => (a ω) ^ (2 : ℕ) * (b ω) ^ (2 : ℕ)) = fun _ : Ω n => (0 : ℝ) := by
              funext ω
              simp [hb_point ω]
            rw [hfun]
            simp
          have hq4_le :
              (∫ ω : Ω n, (q.eval (fun i => Z i ω)) ^ (4 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ)))
                ≤
              (∫ ω : Ω n, (a ω) ^ (4 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ))) := by
            have htail0 :
                6 * (∫ ω : Ω n, (a ω) ^ (2 : ℕ) * (b ω) ^ (2 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ)))
                  + 9 * (∫ ω : Ω n, (b ω) ^ (4 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ)))
                  = 0 := by
              nlinarith [hcross_zero, hb4_zero]
            calc
              (∫ ω : Ω n, (q.eval (fun i => Z i ω)) ^ (4 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ)))
                  ≤
                (∫ ω : Ω n, (a ω) ^ (4 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ)))
                  + 6 * (∫ ω : Ω n, (a ω) ^ (2 : ℕ) * (b ω) ^ (2 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ)))
                  + 9 * (∫ ω : Ω n, (b ω) ^ (4 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ))) := hstep4
              _ = (∫ ω : Ω n, (a ω) ^ (4 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ))) := by
                    have hassoc :
                        (∫ ω : Ω n, (a ω) ^ (4 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ)))
                          + 6 * (∫ ω : Ω n, (a ω) ^ (2 : ℕ) * (b ω) ^ (2 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ)))
                          + 9 * (∫ ω : Ω n, (b ω) ^ (4 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ)))
                          =
                        (∫ ω : Ω n, (a ω) ^ (4 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ)))
                          + (6 * (∫ ω : Ω n, (a ω) ^ (2 : ℕ) * (b ω) ^ (2 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ)))
                            + 9 * (∫ ω : Ω n, (b ω) ^ (4 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ)))) := by
                      ring
                    rw [hassoc]
                    rw [htail0]
                    simp
          have hI2q :
              (∫ ω : Ω n, (q.eval (fun i => Z i ω)) ^ (2 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ)))
                =
              (∫ ω : Ω n, (a ω) ^ (2 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ))) := by
            calc
              (∫ ω : Ω n, (q.eval (fun i => Z i ω)) ^ (2 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ)))
                  =
                (∫ ω : Ω n, (a ω) ^ (2 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ)))
                  + (∫ ω : Ω n, (b ω) ^ (2 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ))) := hI2_split
              _ = (∫ ω : Ω n, (a ω) ^ (2 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ))) + 0 := by
                    rw [hb2_zero]
              _ = (∫ ω : Ω n, (a ω) ^ (2 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ))) := by simp
          calc
            (∫ ω : Ω n, (q.eval (fun i => Z i ω)) ^ (4 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ)))
                ≤
              (∫ ω : Ω n, (a ω) ^ (4 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ))) := hq4_le
            _ ≤
              ((9 : ℝ) ^ (0 : ℕ)) *
                (∫ ω : Ω n, (a ω) ^ (2 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ))) ^ (2 : ℕ) := by
                  simpa using hA4'
            _ =
              ((9 : ℝ) ^ (0 : ℕ)) *
                ((∫ ω : Ω n, (q.eval (fun i => Z i ω)) ^ (2 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ))) ^ (2 : ℕ)) := by
                  rw [hI2q]
      | succ d =>
          set Ia : ℝ := ∫ ω : Ω n, (a ω) ^ (2 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ))
          set Ib : ℝ := ∫ ω : Ω n, (b ω) ^ (2 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ))
          have hsqrtB' :
              Real.sqrt (∫ ω : Ω n, (b ω) ^ (4 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ)))
                ≤
              (3 : ℝ) ^ d * Ib := by
            simpa [Nat.pred_succ, Ib] using hsqrtB
          have hcrossBase :
              (∫ ω : Ω n, (a ω) ^ (2 : ℕ) * (b ω) ^ (2 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ)))
                ≤
              (((3 : ℝ) ^ (Nat.succ d)) * Ia) * (((3 : ℝ) ^ d) * Ib) := by
            calc
              (∫ ω : Ω n, (a ω) ^ (2 : ℕ) * (b ω) ^ (2 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ)))
                  ≤
                Real.sqrt (∫ ω : Ω n, (a ω) ^ (4 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ))) *
                  Real.sqrt (∫ ω : Ω n, (b ω) ^ (4 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ))) := hcs
              _ ≤ (((3 : ℝ) ^ (Nat.succ d)) * Ia) *
                    Real.sqrt (∫ ω : Ω n, (b ω) ^ (4 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ))) := by
                      gcongr
              _ ≤ (((3 : ℝ) ^ (Nat.succ d)) * Ia) * (((3 : ℝ) ^ d) * Ib) := by
                      gcongr
          have hconst :
              (6 : ℝ) * (((3 : ℝ) ^ (Nat.succ d)) * ((3 : ℝ) ^ d))
                = 2 * ((9 : ℝ) ^ (Nat.succ d)) := by
            have hpow9d : (9 : ℝ) ^ d = ((3 : ℝ) ^ d) ^ (2 : ℕ) := by
              calc
                (9 : ℝ) ^ d = (((3 : ℝ) ^ (2 : ℕ)) ^ d) := by norm_num
                _ = (3 : ℝ) ^ (2 * d) := by simp [pow_mul]
                _ = (3 : ℝ) ^ (d * 2) := by simp [Nat.mul_comm]
                _ = ((3 : ℝ) ^ d) ^ (2 : ℕ) := by simp [pow_mul]
            rw [pow_succ, pow_succ, hpow9d]
            ring
          have hcross :
              6 * (∫ ω : Ω n, (a ω) ^ (2 : ℕ) * (b ω) ^ (2 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ)))
                ≤
              2 * ((9 : ℝ) ^ (Nat.succ d)) * Ia * Ib := by
            have hmul :
                6 * (∫ ω : Ω n, (a ω) ^ (2 : ℕ) * (b ω) ^ (2 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ)))
                  ≤
                6 * ((((3 : ℝ) ^ (Nat.succ d)) * Ia) * (((3 : ℝ) ^ d) * Ib)) := by
              exact mul_le_mul_of_nonneg_left hcrossBase (by positivity : (0 : ℝ) ≤ 6)
            have hmul' :
                6 * (∫ ω : Ω n, (a ω) ^ (2 : ℕ) * (b ω) ^ (2 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ)))
                  ≤
                (6 * (((3 : ℝ) ^ (Nat.succ d)) * ((3 : ℝ) ^ d))) * Ia * Ib := by
              simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
            rw [hconst] at hmul'
            simpa [mul_assoc, mul_left_comm, mul_comm] using hmul'
          have hB4'succ :
              (∫ ω : Ω n, (b ω) ^ (4 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ)))
                ≤
              ((9 : ℝ) ^ d) * Ib ^ (2 : ℕ) := by
            simpa [Nat.pred_succ, Ib] using hB4'
          have hbterm :
              9 * (∫ ω : Ω n, (b ω) ^ (4 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ)))
                ≤
              ((9 : ℝ) ^ (Nat.succ d)) * Ib ^ (2 : ℕ) := by
            have h := mul_le_mul_of_nonneg_left hB4'succ (by positivity : (0 : ℝ) ≤ 9)
            simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using h
          have hAterm :
              (∫ ω : Ω n, (a ω) ^ (4 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ)))
                ≤
              ((9 : ℝ) ^ (Nat.succ d)) * Ia ^ (2 : ℕ) := by
            simpa [Ia] using hA4'
          have hsum :
              (∫ ω : Ω n, (a ω) ^ (4 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ)))
                + 6 * (∫ ω : Ω n, (a ω) ^ (2 : ℕ) * (b ω) ^ (2 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ)))
                + 9 * (∫ ω : Ω n, (b ω) ^ (4 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ)))
                ≤
              ((9 : ℝ) ^ (Nat.succ d)) * Ia ^ (2 : ℕ)
                + 2 * ((9 : ℝ) ^ (Nat.succ d)) * Ia * Ib
                + ((9 : ℝ) ^ (Nat.succ d)) * Ib ^ (2 : ℕ) := by
            have h12 :
                (∫ ω : Ω n, (a ω) ^ (4 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ)))
                  + 6 * (∫ ω : Ω n, (a ω) ^ (2 : ℕ) * (b ω) ^ (2 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ)))
                  ≤
                ((9 : ℝ) ^ (Nat.succ d)) * Ia ^ (2 : ℕ)
                  + 2 * ((9 : ℝ) ^ (Nat.succ d)) * Ia * Ib := by
              exact add_le_add hAterm hcross
            have h123 := add_le_add h12 hbterm
            simpa [add_assoc, add_left_comm, add_comm, mul_assoc, mul_left_comm, mul_comm] using h123
          have hbound :
              (∫ ω : Ω n, (q.eval (fun i => Z i ω)) ^ (4 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ)))
                ≤
              ((9 : ℝ) ^ (Nat.succ d)) * Ia ^ (2 : ℕ)
                + 2 * ((9 : ℝ) ^ (Nat.succ d)) * Ia * Ib
                + ((9 : ℝ) ^ (Nat.succ d)) * Ib ^ (2 : ℕ) := by
            exact le_trans hstep4 hsum
          have hsq :
              ((9 : ℝ) ^ (Nat.succ d)) * Ia ^ (2 : ℕ)
                + 2 * ((9 : ℝ) ^ (Nat.succ d)) * Ia * Ib
                + ((9 : ℝ) ^ (Nat.succ d)) * Ib ^ (2 : ℕ)
                =
              ((9 : ℝ) ^ (Nat.succ d)) * (Ia + Ib) ^ (2 : ℕ) := by
            ring
          have hq4 :
              (∫ ω : Ω n, (q.eval (fun i => Z i ω)) ^ (4 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ)))
                ≤
              ((9 : ℝ) ^ (Nat.succ d)) * (Ia + Ib) ^ (2 : ℕ) := by
            simpa [hsq] using hbound
          have hI2q' :
              (∫ ω : Ω n, (q.eval (fun i => Z i ω)) ^ (2 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ)))
                = Ia + Ib := by
            simpa [Ia, Ib] using hI2_split
          calc
            (∫ ω : Ω n, (q.eval (fun i => Z i ω)) ^ (4 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ)))
                ≤
              ((9 : ℝ) ^ (Nat.succ d)) * (Ia + Ib) ^ (2 : ℕ) := hq4
            _ =
              ((9 : ℝ) ^ (Nat.succ d)) *
                ((∫ ω : Ω n, (q.eval (fun i => Z i ω)) ^ (2 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ))) ^ (2 : ℕ)) := by
                  rw [hI2q']
    simpa [Z] using hmain

/-- The `2 → 4` hypercontractive inequality at every stage at `p = 1/2`: for a multilinear
polynomial `q` of degree at most `d` and any `s`,
`∫ |q(replaceOn X Y s)|⁴ ≤ 9^d · (∫ |q(replaceOn X Y s)|²)²`. This is the fourth-moment input of
the Lindeberg third-moment bound. -/

theorem integral_eval_replaceOn_abs_pow_four_le_pow9_degree_mul_sq_integral_eval_replaceOn_pow_two
    (d : ℕ) {n : ℕ} (q : MultilinearPoly n) (hq : MultilinearPoly.hasDegreeAtMost q d)
    (s : Finset (Fin n)) :
    (∫ ω : Ω n,
        |q.eval (fun i =>
            LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)| ^ (4 : ℕ)
        ∂(μΩ (n := n) (1 / 2 : ℝ)))
      ≤
    ((9 : ℝ) ^ d) *
      (∫ ω : Ω n,
          |q.eval (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)| ^ (2 : ℕ)
          ∂(μΩ (n := n) (1 / 2 : ℝ))) ^ (2 : ℕ) := by
  classical
  -- Reduce `|·|^2` and `|·|^4` to plain powers.
  have habs4 :
      (∫ ω : Ω n,
          |q.eval (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)| ^ (4 : ℕ)
          ∂(μΩ (n := n) (1 / 2 : ℝ)))
        =
      (∫ ω : Ω n,
          (q.eval (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)) ^ (4 : ℕ)
          ∂(μΩ (n := n) (1 / 2 : ℝ))) := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards with ω
    simp [abs_pow_four_eq_pow_four]
  have habs2 :
      (∫ ω : Ω n,
          |q.eval (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)| ^ (2 : ℕ)
          ∂(μΩ (n := n) (1 / 2 : ℝ)))
        =
      (∫ ω : Ω n,
          (q.eval (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)) ^ (2 : ℕ)
          ∂(μΩ (n := n) (1 / 2 : ℝ))) := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards with ω
    simp
  -- Apply the support-based lemma with `vars = univ`.
  have hsup : supportedOn (n := n) q (Finset.univ : Finset (Fin n)) := by
    intro S hS
    exact Finset.subset_univ S
  have hmain :=
    integral_eval_replaceOn_pow_four_le_pow9_degree_mul_sq_integral_eval_replaceOn_pow_two_aux
      (n := n) (s := s) (vars := (Finset.univ : Finset (Fin n))) d q hsup hq
  rw [habs4, habs2]
  exact hmain

end CubeGaussian

end
