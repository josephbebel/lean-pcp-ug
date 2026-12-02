import Gaussian.Hermite.ComposedGrowth
import Gaussian.Hermite.ComposedIntegrable
import Gaussian.Hermite.Multivariate
import Gaussian.Hermite.Multi
import Gaussian.Measure.Mean
import Gaussian.IBP.PolyGrowth.Arithmetic
import Gaussian.IBP.PolyGrowth.SectionBounds
import Gaussian.IBP.PolyGrowth.OneDim
import Gaussian.IBP.PolyGrowth.Coordinate

/-!
# Hermite polynomials as eigenfunctions of the noise operator

Gaussian integration by parts for `z ↦ f(a + b z)`, and the univariate eigenvalue identity
`𝔼_Z[h_n(ρx + √(1-ρ²) Z)] = ρⁿ h_n(x)` for `0 ≤ ρ ≤ 1`, proved by strong induction on `n` from the
recurrence `h_{n+2}(y) = y h_{n+1}(y) - (n+1) h_n(y)`.
-/

namespace Gaussian
open Polynomial ProbabilityTheory MeasureTheory Gaussian Gaussian.Hermite

/-- Gaussian integration by parts for composed functions:
`∫ z·f(a+b·z) dγ(z) = b·∫ f'(a+b·z) dγ(z)`, for differentiable `f` such that
`|f(a+bz)| + |b|·|f'(a+bz)| ≤ C (1 + |z|^m) exp(z²/4)`.

It follows from one-dimensional Gaussian integration by parts (`gaussianIBP_1d_poly`) applied to
`g(z) = f(a+bz)` and the chain rule. The growth hypothesis is stated directly for `g` and its
derivative, rather than derived from growth bounds on `f`. -/
lemma gaussianIBP_compose (f : ℝ → ℝ) (a b : ℝ) (hf : Differentiable ℝ f)
    (hg_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ z, |f (a + b * z)| + |b| * |deriv f (a + b * z)| ≤ C * (1 + |z| ^ m) * Real.exp (z ^ 2 / 4)) :
    ∫ z, z * f (a + b * z) ∂(gaussianReal 0 1) =
      b * ∫ z, deriv f (a + b * z) ∂(gaussianReal 0 1) := by
  let g : ℝ → ℝ := fun z => f (a + b * z)
  have hg_diff : Differentiable ℝ g := hf.comp (differentiable_const a |>.add (differentiable_const b |>.mul differentiable_id))
  -- deriv g z = b * deriv f (a + b * z) by chain rule
  have hg_deriv : ∀ z, deriv g z = b * deriv f (a + b * z) := by
    intro z
    have hinner : HasDerivAt (fun t => a + b * t) b z := by
      have h1 : HasDerivAt (fun _ : ℝ => a) 0 z := hasDerivAt_const z a
      have h2 : HasDerivAt (fun t => b * t) b z := by
        have := (hasDerivAt_id z).const_mul b
        simp only [mul_one] at this
        exact this
      convert h1.add h2 using 1
      · simp
    have houter : HasDerivAt f (deriv f (a + b * z)) (a + b * z) :=
      hf.differentiableAt.hasDerivAt
    have hchain := houter.comp z hinner
    have hg_eq : g = f ∘ (fun t => a + b * t) := rfl
    rw [hg_eq, hchain.deriv]
    ring
  have hg_growth' : ∃ C M : ℝ, 0 < C ∧ 0 ≤ M ∧
      ∀ z, |g z| + |deriv g z| ≤ C * (1 + |z| ^ M) * Real.exp (z ^ 2 / 4) := by
    obtain ⟨C, m, hC_pos, hm_nn, hfg_bd⟩ := hg_growth
    refine ⟨C, m, hC_pos, hm_nn, fun z => ?_⟩
    calc |g z| + |deriv g z|
        = |f (a + b * z)| + |b * deriv f (a + b * z)| := by
            simp only [hg_deriv z]; rfl
      _ = |f (a + b * z)| + |b| * |deriv f (a + b * z)| := by rw [abs_mul]
      _ ≤ C * (1 + |z| ^ m) * Real.exp (z ^ 2 / 4) := hfg_bd z
  -- One-dimensional Gaussian integration by parts: `∫ z·g(z) dγ = ∫ g'(z) dγ`.
  have h_ibp := gaussianIBP_1d_poly g hg_diff hg_growth'
  calc ∫ z, z * f (a + b * z) ∂gaussianReal 0 1
      = ∫ z, z * g z ∂gaussianReal 0 1 := by rfl
    _ = ∫ z, deriv g z ∂gaussianReal 0 1 := h_ibp
    _ = ∫ z, b * deriv f (a + b * z) ∂gaussianReal 0 1 := by
        congr 1; ext z; exact hg_deriv z
    _ = b * ∫ z, deriv f (a + b * z) ∂gaussianReal 0 1 := by
        rw [← integral_const_mul]

/-- Univariate noise operator eigenvalue identity `T_ρ h_n = ρⁿ h_n`: for `0 ≤ ρ ≤ 1`,
`𝔼_Z[h_n(ρx + √(1-ρ²)Z)] = ρⁿ h_n(x)` with `Z` standard Gaussian. -/
theorem noiseOp_univariate_hermite (n : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (x : ℝ) :
    ∫ z, aeval (ρ * x + Real.sqrt (1 - ρ^2) * z) (hermite n) ∂(gaussianReal 0 1) =
      ρ ^ n * aeval x (hermite n) := by
  -- Strong induction on `n` using the recurrence `h_{n+1} = x·h_n - n·h_{n-1}`.
  set σ := Real.sqrt (1 - ρ^2) with hσ_def
  have hσ_sq : σ^2 = 1 - ρ^2 := Real.sq_sqrt (by nlinarith [sq_nonneg ρ, hρ.2])
  have hσ_nn : 0 ≤ σ := Real.sqrt_nonneg _
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      -- h_0 = 1, so ∫ 1 dγ = 1 = ρ⁰ · 1
      simp only [hermite_zero, map_one, pow_zero, one_mul]
      rw [MeasureTheory.integral_const]
      have hmeas : (gaussianReal 0 1).real Set.univ = 1 := by
        simp only [Measure.real, measure_univ, ENNReal.toReal_one]
      simp only [hmeas, one_smul]
    | 1 =>
      -- h_1(y) = y, so ∫ (ρx + σz) dγ = ρx + σ·∫z dγ = ρx + 0 = ρ·x
      simp only [hermite_one, aeval_X, pow_one]
      have h_int_id : Integrable (fun z => z) (gaussianReal 0 1) := by
        have h := ProbabilityTheory.memLp_id_gaussianReal' (μ := 0) (v := 1) (p := 1) ENNReal.one_ne_top
        exact memLp_one_iff_integrable.mp h
      have h_int1 : Integrable (fun _ : ℝ => ρ * x) (gaussianReal 0 1) := integrable_const _
      have h_int2 : Integrable (fun z => σ * z) (gaussianReal 0 1) := Integrable.const_mul h_int_id σ
      calc ∫ z, ρ * x + σ * z ∂(gaussianReal 0 1)
          = ∫ z, (ρ * x) ∂(gaussianReal 0 1) + ∫ z, σ * z ∂(gaussianReal 0 1) := by
            rw [← integral_add h_int1 h_int2]
        _ = ρ * x + σ * ∫ z, z ∂(gaussianReal 0 1) := by
            rw [MeasureTheory.integral_const]
            rw [MeasureTheory.integral_const_mul (μ := gaussianReal 0 1) (r := σ) (f := fun z : ℝ => z)]
            simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
        _ = ρ * x + σ * 0 := by rw [ProbabilityTheory.integral_id_gaussianReal]
        _ = ρ * x := by ring
    | n + 2 =>
      -- Use recursion: h_{n+2}(y) = y·h_{n+1}(y) - (n+1)·h_n(y)
      have ih_n1 := ih (n + 1) (by omega)
      have ih_n := ih n (by omega)
      have h_recursion : ∀ y, aeval y (hermite (n + 2)) =
          y * aeval y (hermite (n + 1)) - (n + 1 : ℝ) * aeval y (hermite n) := by
        intro y
        rw [aeval_hermite_succ]
        have h_idx : n + 1 - 1 = n := Nat.add_sub_cancel n 1
        have h_cast : (↑(n + 1) : ℝ) = ↑n + 1 := by push_cast; ring
        simp only [h_idx, h_cast]
      have h_ae_recursion :
          (fun z => aeval (ρ * x + σ * z) (hermite (n + 2))) =ᵐ[gaussianReal 0 1]
          (fun z => (ρ * x + σ * z) * aeval (ρ * x + σ * z) (hermite (n + 1)) -
                    (n + 1 : ℝ) * aeval (ρ * x + σ * z) (hermite n)) := by
        filter_upwards with z
        exact h_recursion (ρ * x + σ * z)
      rw [MeasureTheory.integral_congr_ae h_ae_recursion]
      rw [integral_sub
          (linear_mul_hermite_composed_integrable_gaussianReal (n + 1) (ρ * x) σ)
          ((hermite_composed_integrable_gaussianReal n (ρ * x) σ).const_mul _)]
      have h_linear_split : ∀ z, (ρ * x + σ * z) * aeval (ρ * x + σ * z) (hermite (n + 1)) =
          ρ * x * aeval (ρ * x + σ * z) (hermite (n + 1)) +
          σ * (z * aeval (ρ * x + σ * z) (hermite (n + 1))) := by
        intro z; ring
      have h_ae_linear :
          (fun z => (ρ * x + σ * z) * aeval (ρ * x + σ * z) (hermite (n + 1))) =ᵐ[gaussianReal 0 1]
          (fun z => ρ * x * aeval (ρ * x + σ * z) (hermite (n + 1)) +
                    σ * (z * aeval (ρ * x + σ * z) (hermite (n + 1)))) := by
        filter_upwards with z; exact h_linear_split z
      rw [MeasureTheory.integral_congr_ae h_ae_linear]
      rw [integral_add
          ((hermite_composed_integrable_gaussianReal (n + 1) (ρ * x) σ).const_mul _)
          ((z_mul_hermite_composed_integrable_gaussianReal (n + 1) (ρ * x) σ).const_mul _)]
      rw [integral_const_mul, integral_const_mul, integral_const_mul]
      rw [ih_n1]
      -- Apply IBP for the z·h_{n+1} term: ∫ z·h_{n+1}(ρx + σz) dγ = σ·∫ h'_{n+1}(ρx + σz) dγ
      have h_ibp := gaussianIBP_compose (fun y => aeval y (hermite (n + 1))) (ρ * x) σ
          (differentiable_aeval_hermite (n + 1))
          (hermite_composed_growth_for_gaussianIBP (n + 1) (ρ * x) σ)
      rw [h_ibp]
      -- h'_{n+1} = (n+1)·h_n
      have h_idx : n + 1 - 1 = n := Nat.add_sub_cancel n 1
      have h_cast : (↑(n + 1) : ℝ) = ↑n + 1 := by push_cast; ring
      have h_deriv_eq : ∀ z, deriv (fun y => aeval y (hermite (n + 1))) (ρ * x + σ * z) =
          (n + 1 : ℝ) * aeval (ρ * x + σ * z) (hermite n) := by
        intro z
        have := congrFun (deriv_aeval_hermite (n + 1)) (ρ * x + σ * z)
        simp only [h_idx, h_cast] at this
        exact this
      have h_ae_deriv :
          (fun z => deriv (fun y => aeval y (hermite (n + 1))) (ρ * x + σ * z)) =ᵐ[gaussianReal 0 1]
          (fun z => (n + 1 : ℝ) * aeval (ρ * x + σ * z) (hermite n)) := by
        filter_upwards with z; exact h_deriv_eq z
      rw [MeasureTheory.integral_congr_ae h_ae_deriv]
      rw [MeasureTheory.integral_const_mul (μ := gaussianReal 0 1) (r := (n + 1 : ℝ))
        (f := fun z : ℝ => aeval (ρ * x + σ * z) (hermite n))]
      rw [ih_n]
      -- `ρx·ρ^{n+1} h_{n+1}(x) + σ²(n+1)ρⁿ h_n(x) - (n+1)ρⁿ h_n(x) = ρ^{n+2} h_{n+2}(x)`,
      -- using `σ² = 1 - ρ²` and the recurrence at `x`.
      rw [h_recursion x]
      ring_nf
      rw [hσ_sq]
      ring
end Gaussian
