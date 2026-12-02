import Gaussian.Measure.Mean
import Gaussian.NoiseOp.Basic
import Gaussian.NoiseStability.Basic
import Gaussian.NoiseStability.Lemmas
import Gaussian.NoiseStability.Integrable
import Gaussian.NoiseStability.Clamp
import Gaussian.Bivariate.Coupling.Alternative
import Gaussian.NoiseOp.Interval  -- for gaussianNoiseOp_mem_Icc01

/-!
# Noise stability as a squared noise operator

For measurable `[0, 1]`-valued `f` and `ρ ∈ [0, 1]`,
`Stab_ρ(f) = E[(U_{√ρ} f)²] = E[Sq(U_{√ρ} f)]`, where `Sq = clampedSq` is the clamped square.
-/

namespace Gaussian
open _root_.MeasureTheory Gaussian

/-- **Noise stability as a squared noise operator.** For measurable `f : ℝⁿ → [0,1]` and
`0 ≤ ρ ≤ 1`,

  Stab_ρ(f) = E_X[Sq(U_{√ρ} f(X))],

where `Sq = clampedSq` is the clamped square, which agrees with `x²` on `[0,1]`; since `U_{√ρ} f`
is `[0,1]`-valued this is `E_X[(U_{√ρ} f(X))²]`.

**Proof idea**: Let g = U_{√ρ} f. We expand:
  E_X[g(X)²] = E_X[E_{Z₁}[f(√ρ X + √(1-ρ) Z₁)] · E_{Z₂}[f(√ρ X + √(1-ρ) Z₂)]]
             = E_{X,Z₁,Z₂}[f(X') · f(Y')]

where X' = √ρ X + √(1-ρ) Z₁ and Y' = √ρ X + √(1-ρ) Z₂. The pair (X', Y') is a pair of
ρ-correlated standard Gaussians, since Cov(X'ᵢ, Y'ᵢ) = ρ·Var(Xᵢ) = ρ.

This is the form used in the Majority is Stablest proof to apply Lipschitz lemmas.

**Reference**: Filmus–Kindler–Mossel–Wimmer, *Invariance principle on the slice*. -/
lemma gaussianNoiseStability_as_Sq (n : ℕ) (ρ : ℝ) (f : (Fin n → ℝ) → ℝ)
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hf_meas : Measurable f) :
    gaussianNoiseStability n ρ f =
    Gaussian.gaussianMean n (fun x => clampedSq (gaussianNoiseOp n (Real.sqrt ρ) f x)) := by
  -- For [0,1]-valued f, the noise operator U_{√ρ} f is also [0,1]-valued
  have hUf_bdd : ∀ x, 0 ≤ gaussianNoiseOp n (Real.sqrt ρ) f x ∧
                       gaussianNoiseOp n (Real.sqrt ρ) f x ≤ 1 :=
    gaussianNoiseOp_mem_Icc01 n (Real.sqrt ρ) f hf
  -- Therefore clampedSq agrees with squaring
  have hSq_eq : ∀ x, clampedSq (gaussianNoiseOp n (Real.sqrt ρ) f x) =
      (gaussianNoiseOp n (Real.sqrt ρ) f x)^2 := by
    intro x
    exact clampedSq_eq_sq_of_mem_Icc01 (hUf_bdd x).1 (hUf_bdd x).2
  -- Rewrite RHS using the square form
  rw [Gaussian.gaussianMean_eq_of_pointwise hSq_eq]

  let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)

  -- Extract boundedness from [0,1]-valued
  have hf_bdd : ∃ M : ℝ, ∀ y, |f y| ≤ M := by
    use 1
    intro y
    rw [abs_le]
    constructor
    · linarith [(hf y).1]
    · exact (hf y).2

  -- Step 1: Expand LHS using bivariateGaussian_pi_integral_eq
  -- LHS = ∫∫ f(z₁) f(ρz₁ + √(1-ρ²)z₂) dγn dγn
  have lhs_eq : gaussianNoiseStability n ρ f =
      ∫ (z₁ : Fin n → ℝ), ∫ (z₂ : Fin n → ℝ),
        f z₁ * f (fun i => ρ * z₁ i + Real.sqrt (1 - ρ^2) * z₂ i) ∂γn ∂γn := by
    unfold gaussianNoiseStability
    have h_int := gaussianNoiseStability_integrable n ρ f hf_meas hf_bdd
    exact bivariateGaussian_pi_integral_eq n ρ f hf_meas h_int

  -- `√(1 - (√ρ)²) = √(1 - ρ)`
  have h_sqrt_simp : Real.sqrt (1 - (Real.sqrt ρ)^2) = Real.sqrt (1 - ρ) := by
    congr 1
    rw [Real.sq_sqrt hρ]

  -- Step 2: Expand RHS: E_X[(U_{√ρ} f(X))²]
  --       = E_X[(E_Z[f(√ρ X + √(1-ρ) Z)])²]
  --       = E_X[E_{Z₁,Z₂}[f(√ρ X + √(1-ρ) Z₁) · f(√ρ X + √(1-ρ) Z₂)]]  (by sq_integral_eq_double_integral)
  --       = E_{X,Z₁,Z₂}[f(√ρ X + √(1-ρ) Z₁) · f(√ρ X + √(1-ρ) Z₂)]     (by Fubini)
  have rhs_eq : Gaussian.gaussianMean n (fun x => (gaussianNoiseOp n (Real.sqrt ρ) f x)^2) =
      ∫ (x : Fin n → ℝ), ∫ (z₁ : Fin n → ℝ), ∫ (z₂ : Fin n → ℝ),
        f (fun i => Real.sqrt ρ * x i + Real.sqrt (1 - ρ) * z₁ i) *
        f (fun i => Real.sqrt ρ * x i + Real.sqrt (1 - ρ) * z₂ i) ∂γn ∂γn ∂γn := by
    -- The noise operator can be rewritten with the simplified sqrt
    have hNoiseOp_simp : ∀ x, gaussianNoiseOp n (Real.sqrt ρ) f x =
        ∫ (z : Fin n → ℝ), f (fun i => Real.sqrt ρ * x i + Real.sqrt (1 - ρ) * z i) ∂γn := by
      intro x
      unfold gaussianNoiseOp
      simp only [h_sqrt_simp]
      rfl
    unfold Gaussian.gaussianMean _root_.gaussianMean
    simp only [hNoiseOp_simp]
    apply MeasureTheory.integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x
    show (∫ (z : Fin n → ℝ), f (fun i => Real.sqrt ρ * x i + Real.sqrt (1 - ρ) * z i) ∂γn) ^ 2 =
         ∫ (z₁ : Fin n → ℝ), ∫ (z₂ : Fin n → ℝ),
           f (fun i => Real.sqrt ρ * x i + Real.sqrt (1 - ρ) * z₁ i) *
           f (fun i => Real.sqrt ρ * x i + Real.sqrt (1 - ρ) * z₂ i) ∂γn ∂γn
    -- Expand the square as product of integrals then use Fubini
    rw [sq, ← MeasureTheory.integral_prod_mul, MeasureTheory.integral_prod]
    -- Integrability
    obtain ⟨M, hM⟩ := hf_bdd
    have hmeas_prod : AEStronglyMeasurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
        f (fun i => Real.sqrt ρ * x i + Real.sqrt (1 - ρ) * z.1 i) *
        f (fun i => Real.sqrt ρ * x i + Real.sqrt (1 - ρ) * z.2 i)) (γn.prod γn) := by
      apply Measurable.aestronglyMeasurable
      apply Measurable.mul
      · exact hf_meas.comp (Measurable.of_eval (fun i =>
          (measurable_const.mul measurable_const).add
          (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst))))
      · exact hf_meas.comp (Measurable.of_eval (fun i =>
          (measurable_const.mul measurable_const).add
          (measurable_const.mul ((measurable_pi_apply i).comp measurable_snd))))
    have hbdd : ∀ z : (Fin n → ℝ) × (Fin n → ℝ),
        ‖f (fun i => Real.sqrt ρ * x i + Real.sqrt (1 - ρ) * z.1 i) *
         f (fun i => Real.sqrt ρ * x i + Real.sqrt (1 - ρ) * z.2 i)‖ ≤ M * M := by
      intro ⟨z₁, z₂⟩
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |f (fun i => Real.sqrt ρ * x i + Real.sqrt (1 - ρ) * z₁ i)| ≤ M := hM _
      have h2 : |f (fun i => Real.sqrt ρ * x i + Real.sqrt (1 - ρ) * z₂ i)| ≤ M := hM _
      have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg (f (fun _ => 0))) (hM _)
      exact mul_le_mul h1 h2 (abs_nonneg _) hM_nonneg
    exact MeasureTheory.Integrable.of_bound hmeas_prod (M * M) (Filter.Eventually.of_forall hbdd)

  -- Step 3: Show equality via triple_integral_eq_double_integral
  rw [lhs_eq, rhs_eq]
  exact (triple_integral_eq_double_integral n ρ f hρ hρ1 hf_meas hf_bdd).symm
end Gaussian
