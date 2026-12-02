import Gaussian.Measure.Basic
import Gaussian.Bivariate.Basic
import Gaussian.NoiseStability.Correlation
import Boolean.Polynomial.InfluenceBounds
import Gaussian.NoiseStability.BooleanBridge
import Gaussian.Borell.HalfspaceIndicator
import Gaussian.OU.ViaNoiseOp
import Gaussian.Borell.CrossingCore
import Gaussian.Hermite.Expansion.CorrelatedParseval
import Gaussian.Hermite.Expansion.Parseval
import Gaussian.Hermite.Multi.Coeff
import Gaussian.Hermite.Expansion.LinearApproxCoeff

/-!
# Correlation decay for correlated Gaussians

For `0 < ρ < 1`, let `(X, Y)` be standard Gaussian vectors in `ℝⁿ` whose coordinate pairs
`(Xᵢ, Yᵢ)` are independent with correlation `ρ`. For square-integrable `g : ℝⁿ → ℝ`,

  `Cov(g(X), g(Y)) ≤ ρ · Var(g(X))`.

With the Hermite expansion `g = ∑_α ĝ_α H_α`, Mehler's formula gives
`E[g(X) g(Y)] = ∑_α ρ^|α| ĝ_α²`, so `Cov(g(X), g(Y)) = ∑_{α ≠ 0} ρ^|α| ĝ_α²`, while
`Var(g) = ∑_{α ≠ 0} ĝ_α²`; the inequality follows from `ρ^k ≤ ρ` for `k ≥ 1`.

## Main results

* `covariance_correlated_le_rho_variance`: the inequality on `ℝⁿ`;
* `covariance_correlated_le_rho_variance_1d`: the case `n = 1`, stated for the bivariate Gaussian
  on `ℝ × ℝ`;
* `sum_covariance_correlated_le_rho_sum_variance`: the sum over the coordinates of a vector field;
* `gradEnergy_ge_two_mul_one_sub_rho_mul_varianceSum`: for `g : ℝⁿ → ℝⁿ`,
  `E[∑ᵢ (gᵢ(X) - gᵢ(Y))²] ≥ 2(1-ρ) ∑ᵢ Var(gᵢ)`. Applied to `g = ∇v`, it shows that a small
  correlated gradient-difference energy forces a small variance of `∇v`, as in Section 6 of
  Mossel–Neeman, *Robust optimality of Gaussian noise stability*.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open scoped InnerProductSpace
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

/-- `ρ^|α| ≤ ρ` for a nonzero multi-index `α` when `0 ≤ ρ ≤ 1`. -/
lemma rpow_multiDegree_le_rho (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (α : Fin n → ℕ) (hα : α ≠ 0) :
    ρ ^ multiDegree α ≤ ρ := by
  have hdeg : 1 ≤ multiDegree α := by
    have hdeg0 : multiDegree α ≠ 0 := by
      intro hdeg0
      have hα0 : α = 0 := by
        funext i
        have hi : α i ≤ multiDegree α := by
          -- `α i` is one summand in `multiDegree α = ∑ j, α j`.
          simpa [multiDegree] using
            (Finset.single_le_sum (f := fun j : Fin n => α j) (s := Finset.univ)
              (fun j _ => Nat.zero_le (α j)) (Finset.mem_univ i))
        have : α i ≤ 0 := by simpa [hdeg0] using hi
        exact Nat.eq_zero_of_le_zero this
      exact hα hα0
    exact Nat.one_le_iff_ne_zero.2 hdeg0
  calc
    ρ ^ multiDegree α ≤ ρ ^ 1 := pow_le_pow_of_le_one hρ.1 hρ.2 hdeg
    _ = ρ := by simp

/-- Correlation decay on `ℝⁿ`: for `g ∈ L²(γₙ)` and `0 < ρ < 1`,
`E_ρ[g(X) g(Y)] - (E g)² ≤ ρ · Var(g)`, where `E_ρ` is the expectation over `ρ`-correlated
standard Gaussian vectors (`gaussianExpectation`).

The proof expands `g` in Hermite polynomials:
`Cov_ρ(g(X), g(Y)) = ∑_{α≠0} ρ^|α| ĝ_α² ≤ ρ · ∑_{α≠0} ĝ_α² = ρ · Var(g)`,
since `ρ^k ≤ ρ` for `k ≥ 1` when `0 ≤ ρ ≤ 1`.
-/
lemma covariance_correlated_le_rho_variance
    (g : (Fin n → ℝ) → ℝ)
    (hg_L2 : MemLp g 2 (gaussianPi n))
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) :
    let μ := gaussianPi n
    let E_g := ∫ x, g x ∂μ
    let Var_g := ∫ x, (g x - E_g)^2 ∂μ
    let Cov_ρ := gaussianExpectation ρ (fun x y => g x * g y) - E_g^2
    Cov_ρ ≤ ρ * Var_g := by
  classical
  intro μ E_g Var_g Cov_ρ
  have hρ01 : 0 ≤ ρ ∧ ρ ≤ 1 := ⟨le_of_lt hρ.1, le_of_lt hρ.2⟩

  -- Hermite coefficient shorthand.
  let c : (Fin n → ℕ) → ℝ := fun α => hermiteCoeff (n := n) g α

  -- Mean = constant Hermite coefficient.
  have hmean : c 0 = E_g := by
    simp [c, E_g, μ, hermiteCoeff, gaussianPi, hermiteMulti]

  -- Summability of squared coefficients.
  have h_sq_summ : Summable (fun α : Fin n → ℕ => (c α) ^ 2) := by
    -- Start from `ℓ²` summability of inner products against an orthonormal system.
    have hs0 :
        Summable (fun α : Fin n → ℕ => ‖⟪hermiteL2 (n := n) α, hg_L2.toLp g⟫_ℝ‖ ^ 2) := by
      simpa using
        (Orthonormal.inner_products_summable (𝕜 := ℝ) (v := hermiteL2 (n := n))
          (x := hg_L2.toLp g) (hermiteL2_orthonormal (n := n)))
    have hs1 :
        Summable (fun α : Fin n → ℕ => (⟪hermiteL2 (n := n) α, hg_L2.toLp g⟫_ℝ) ^ 2) := by
      refine hs0.congr (fun α => ?_)
      simp [Real.norm_eq_abs, sq_abs]
    refine hs1.congr (fun α => ?_)
    have hα := Hermite.hermiteCoeff_eq_inner_hermiteL2_toLp (n := n) g hg_L2 α
    simp [c, hα]

  -- Parseval: `∑ c(α)^2 = ∫ g^2`.
  have h_parseval :
      (∑' α : Fin n → ℕ, (c α) ^ 2) = ∫ x : Fin n → ℝ, (g x) ^ 2 ∂μ := by
    simpa [c, μ] using (Hermite.hermiteCoeff_parseval (n := n) g hg_L2)

  -- Correlated Parseval (Mehler): `E_ρ[g(X)g(Y)] = ∑ ρ^{|α|} c(α)^2`.
  have h_corr :
      gaussianExpectation (n := n) ρ (fun x y => g x * g y) =
        ∑' α : Fin n → ℕ, (ρ ^ (multiDegree α)) * (c α) ^ 2 := by
    simpa [c] using (Hermite.correlatedParseval_coeff (n := n) ρ hρ g hg_L2)

  -- Summability of the correlated Hermite series.
  have h_corr_summ :
      Summable (fun α : Fin n → ℕ => (ρ ^ (multiDegree α)) * (c α) ^ 2) := by
    refine h_sq_summ.of_norm_bounded ?_
    intro α
    have hpow_le1 : ρ ^ (multiDegree α) ≤ 1 := by
      have := pow_le_pow_of_le_one hρ01.1 hρ01.2 (Nat.zero_le (multiDegree α))
      simpa using this
    have hnonneg : 0 ≤ (c α) ^ 2 := sq_nonneg _
    have hpow_nonneg : 0 ≤ ρ ^ (multiDegree α) := pow_nonneg hρ01.1 _
    have hnonneg2 : 0 ≤ (ρ ^ (multiDegree α)) * (c α) ^ 2 := mul_nonneg hpow_nonneg hnonneg
    have hn1 : ‖(ρ ^ (multiDegree α)) * (c α) ^ 2‖ = (ρ ^ (multiDegree α)) * (c α) ^ 2 := by
      simpa using (Real.norm_of_nonneg hnonneg2)
    have hn2 : ‖(c α) ^ 2‖ = (c α) ^ 2 := by
      simp
    simpa [hn1, hn2] using (mul_le_mul_of_nonneg_right hpow_le1 hnonneg)

  -- Covariance as the `α ≠ 0` part of the correlated Hermite series.
  have hCov_series :
      Cov_ρ =
        ∑' α : Fin n → ℕ, if α = 0 then 0 else (ρ ^ (multiDegree α)) * (c α) ^ 2 := by
    have hsplit := (h_corr_summ.tsum_eq_add_tsum_ite (b := (0 : Fin n → ℕ)))
    have hterm0 :
        (ρ ^ (multiDegree (0 : Fin n → ℕ))) * (c (0 : Fin n → ℕ)) ^ 2 = (E_g) ^ 2 := by
      simp [multiDegree, c, hmean]
    have :
        gaussianExpectation ρ (fun x y => g x * g y) - E_g ^ 2 =
          ∑' α : Fin n → ℕ, if α = 0 then 0 else (ρ ^ (multiDegree α)) * (c α) ^ 2 := by
      calc
        gaussianExpectation ρ (fun x y => g x * g y) - E_g ^ 2
            = (∑' α : Fin n → ℕ, (ρ ^ (multiDegree α)) * (c α) ^ 2) - E_g ^ 2 := by
                  simp [h_corr]
        _ = ((ρ ^ (multiDegree (0 : Fin n → ℕ))) * (c (0 : Fin n → ℕ)) ^ 2 +
              ∑' α : Fin n → ℕ, if α = 0 then 0 else (ρ ^ (multiDegree α)) * (c α) ^ 2) -
            E_g ^ 2 := by
              simpa [Function.update, eq_comm, add_comm, add_left_comm, add_assoc] using congrArg id hsplit
        _ = ∑' α : Fin n → ℕ, if α = 0 then 0 else (ρ ^ (multiDegree α)) * (c α) ^ 2 := by
              simp [hterm0]
    simpa [Cov_ρ] using this

  -- A variance identity: `E[(g - Eg)^2] = E[g^2] - (Eg)^2`.
  have hVar_id :
      Var_g = (∫ x : Fin n → ℝ, (g x) ^ 2 ∂μ) - (E_g) ^ 2 := by
    have : MeasureTheory.IsProbabilityMeasure μ := by
      simpa [μ] using (inferInstance : MeasureTheory.IsProbabilityMeasure (gaussianPi n))
    have h_int_g : Integrable g μ :=
      (hg_L2.integrable (q := (2 : ENNReal)) (hq1 := by norm_num))
    have h_int_g2 : Integrable (fun x : Fin n → ℝ => (g x) ^ 2) μ := hg_L2.integrable_sq
    have h_int_mul : Integrable (fun x : Fin n → ℝ => (2 * E_g) * g x) μ :=
      (h_int_g.const_mul (2 * E_g))
    have h_int1 : Integrable (fun x : Fin n → ℝ => (g x) ^ 2 - (2 * E_g) * g x) μ :=
      h_int_g2.sub h_int_mul
    have hsq_ae :
        (fun x : Fin n → ℝ => (g x - E_g) ^ 2) =ᵐ[μ]
          fun x => (g x) ^ 2 - (2 * E_g) * g x + (E_g) ^ 2 := by
      refine Filter.Eventually.of_forall ?_
      intro x
      ring
    -- Integrate the expanded square.
    have hsq_ae' :
        (fun x : Fin n → ℝ => (g x - E_g) ^ 2) =ᵐ[μ]
          fun x => ((g x) ^ 2 - (2 * E_g) * g x) + (E_g) ^ 2 := by
      filter_upwards [hsq_ae] with x hx
      simpa [sub_eq_add_neg, add_assoc] using hx
    calc
      Var_g = ∫ x : Fin n → ℝ, (g x - E_g) ^ 2 ∂μ := by simp [Var_g]
      _ = ∫ x : Fin n → ℝ, ((g x) ^ 2 - (2 * E_g) * g x) + (E_g) ^ 2 ∂μ :=
            MeasureTheory.integral_congr_ae hsq_ae'
      _ = (∫ x : Fin n → ℝ, ((g x) ^ 2 - (2 * E_g) * g x) ∂μ) + (E_g) ^ 2 := by
            simpa using
              (MeasureTheory.integral_add h_int1 (MeasureTheory.integrable_const (E_g ^ 2)))
      _ = ((∫ x : Fin n → ℝ, (g x) ^ 2 ∂μ) - ∫ x : Fin n → ℝ, (2 * E_g) * g x ∂μ) + (E_g) ^ 2 := by
            simpa using (by
              have := (MeasureTheory.integral_sub h_int_g2 h_int_mul)
              exact this)
      _ = ((∫ x : Fin n → ℝ, (g x) ^ 2 ∂μ) - (2 * E_g) * (∫ x : Fin n → ℝ, g x ∂μ)) + (E_g) ^ 2 := by
            have hconst :
                (∫ x : Fin n → ℝ, (2 * E_g) * g x ∂μ) =
                  (2 * E_g) * (∫ x : Fin n → ℝ, g x ∂μ) :=
              MeasureTheory.integral_const_mul (μ := μ) (2 * E_g) g
            simp [hconst]
      _ = ((∫ x : Fin n → ℝ, (g x) ^ 2 ∂μ) - (2 * E_g) * E_g) + (E_g) ^ 2 := by
            simp [E_g]
      _ = (∫ x : Fin n → ℝ, (g x) ^ 2 ∂μ) - (E_g) ^ 2 := by ring

  -- Rewrite variance as a Hermite series over `α ≠ 0`.
  have hVar_series :
      Var_g = ∑' α : Fin n → ℕ, if α = 0 then 0 else (c α) ^ 2 := by
    have hsplit := (h_sq_summ.tsum_eq_add_tsum_ite (b := (0 : Fin n → ℕ)))
    have hterm0 : (c (0 : Fin n → ℕ)) ^ 2 = (E_g) ^ 2 := by
      simp [hmean]
    calc
      Var_g
          = (∑' α : Fin n → ℕ, (c α) ^ 2) - (E_g) ^ 2 := by
              simp [hVar_id, h_parseval]
      _ = ((c (0 : Fin n → ℕ)) ^ 2 +
            ∑' α : Fin n → ℕ, if α = 0 then 0 else (c α) ^ 2) - (E_g) ^ 2 := by
            simpa [Function.update, eq_comm, add_comm, add_left_comm, add_assoc] using congrArg id hsplit
      _ = ∑' α : Fin n → ℕ, if α = 0 then 0 else (c α) ^ 2 := by
            simp [hterm0]

  -- Compare the two series termwise and conclude.
  have h_ite_summ :
      Summable (fun α : Fin n → ℕ => if α = 0 then 0 else (ρ ^ (multiDegree α)) * (c α) ^ 2) := by
    classical
    have h_upd :
        (fun α : Fin n → ℕ => if α = 0 then 0 else (ρ ^ (multiDegree α)) * (c α) ^ 2) =
          Function.update (fun α : Fin n → ℕ => (ρ ^ (multiDegree α)) * (c α) ^ 2) 0 0 := by
      funext α
      by_cases hα0 : α = 0 <;> simp [Function.update, hα0]
    simpa [h_upd] using (h_corr_summ.update (0 : Fin n → ℕ) 0)
  have h_ite_summ2 :
      Summable (fun α : Fin n → ℕ => if α = 0 then 0 else ρ * (c α) ^ 2) := by
    have : Summable (fun α : Fin n → ℕ => ρ * (c α) ^ 2) := (h_sq_summ.mul_left ρ)
    classical
    have h_upd :
        (fun α : Fin n → ℕ => if α = 0 then 0 else ρ * (c α) ^ 2) =
          Function.update (fun α : Fin n → ℕ => ρ * (c α) ^ 2) 0 0 := by
      funext α
      by_cases hα0 : α = 0 <;> simp [Function.update, hα0]
    simpa [h_upd] using (this.update (0 : Fin n → ℕ) 0)
  have hterm_le :
      ∀ α : Fin n → ℕ, (if α = 0 then 0 else (ρ ^ (multiDegree α)) * (c α) ^ 2) ≤
        (if α = 0 then 0 else ρ * (c α) ^ 2) := by
    intro α
    by_cases hα0 : α = 0
    · simp [hα0]
    · have hpow_le : ρ ^ multiDegree α ≤ ρ := rpow_multiDegree_le_rho (n := n) ρ hρ01 α hα0
      have hnonneg : 0 ≤ (c α) ^ 2 := sq_nonneg _
      simp [hα0, mul_le_mul_of_nonneg_right hpow_le hnonneg]
  have htsum_le :
      (∑' α : Fin n → ℕ, if α = 0 then 0 else (ρ ^ (multiDegree α)) * (c α) ^ 2) ≤
        ∑' α : Fin n → ℕ, if α = 0 then 0 else ρ * (c α) ^ 2 :=
    Summable.tsum_le_tsum hterm_le h_ite_summ h_ite_summ2

  -- Pull out the constant `ρ` from the RHS series.
  have hR :
      (∑' α : Fin n → ℕ, if α = 0 then 0 else ρ * (c α) ^ 2) =
        ρ * (∑' α : Fin n → ℕ, if α = 0 then 0 else (c α) ^ 2) := by
    have hfun :
        (fun α : Fin n → ℕ => if α = 0 then 0 else ρ * (c α) ^ 2) =
          fun α : Fin n → ℕ => ρ * (if α = 0 then 0 else (c α) ^ 2) := by
      funext α
      by_cases hα0 : α = 0 <;> simp [hα0]
    have hts :
        (∑' α : Fin n → ℕ, ρ * (if α = 0 then 0 else (c α) ^ 2)) =
          ρ * (∑' α : Fin n → ℕ, if α = 0 then 0 else (c α) ^ 2) := by
      simpa using
        (tsum_mul_left (f := fun α : Fin n → ℕ => if α = 0 then 0 else (c α) ^ 2) (a := ρ))
    have hts' :
        (∑' α : Fin n → ℕ, if α = 0 then 0 else ρ * (c α) ^ 2) =
          ∑' α : Fin n → ℕ, ρ * (if α = 0 then 0 else (c α) ^ 2) := by
      refine tsum_congr ?_
      intro α
      by_cases hα0 : α = 0 <;> simp [hα0]
    simpa [hts'] using hts

  calc
    Cov_ρ
        = ∑' α : Fin n → ℕ, if α = 0 then 0 else (ρ ^ (multiDegree α)) * (c α) ^ 2 := hCov_series
    _ ≤ ∑' α : Fin n → ℕ, if α = 0 then 0 else ρ * (c α) ^ 2 := htsum_le
    _ = ρ * Var_g := by simp [hVar_series, hR]

/-! ## 1D version (as a transport of the `n = 1` statement) -/

/-- Correlation decay on `ℝ`: for `f ∈ L²(γ₁)` and `0 < ρ < 1`, the covariance
`∫ f(x) f(y) d(bivariateGaussian ρ) - (E f)²` is at most `ρ · Var(f)`.

This is `covariance_correlated_le_rho_variance` for `n = 1`, transported along
the measurable equivalences `Fin 1 → ℝ ≃ᵐ ℝ` and `Fin 1 → ℝ × ℝ ≃ᵐ ℝ × ℝ`.
-/
lemma covariance_correlated_le_rho_variance_1d
    (f : ℝ → ℝ)
    (hf_L2 : MemLp f 2 (gaussianReal 0 1))
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) :
    let μ := gaussianReal 0 1
    let E_f := ∫ x, f x ∂μ
    let Var_f := ∫ x, (f x - E_f) ^ 2 ∂μ
    let Cov_ρ := ∫ xy : ℝ × ℝ, f xy.1 * f xy.2 ∂(bivariateGaussian ρ) - E_f ^ 2
    Cov_ρ ≤ ρ * Var_f := by
  classical
  intro μ E_f Var_f Cov_ρ
  -- Identify `Fin 1 → ℝ` with `ℝ`.
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
  have hμ : MeasurePreserving e (gaussianPi 1) μ := by
    change MeasurePreserving (fun f : Fin 1 → ℝ => f 0)
      (MeasureTheory.Measure.pi (fun _ : Fin 1 => gaussianReal 0 1)) (gaussianReal 0 1)
    exact MeasureTheory.measurePreserving_piUnique (fun _ : Fin 1 => gaussianReal 0 1)
  let g : (Fin 1 → ℝ) → ℝ := fun x => f (e x)
  have hg_L2 : MemLp g 2 (gaussianPi 1) := by
    simpa [g, Function.comp_def] using (hf_L2.comp_measurePreserving hμ)

  have hE :
      (∫ x : Fin 1 → ℝ, g x ∂(gaussianPi 1)) = E_f := by
    have := MeasureTheory.MeasurePreserving.integral_comp (h₁ := hμ) (h₂ := e.measurableEmbedding) (g := f)
    simpa [g, E_f] using this
  have hVar :
      (∫ x : Fin 1 → ℝ, (g x - (∫ y : Fin 1 → ℝ, g y ∂(gaussianPi 1))) ^ 2 ∂(gaussianPi 1)) = Var_f := by
    have := MeasureTheory.MeasurePreserving.integral_comp (h₁ := hμ) (h₂ := e.measurableEmbedding)
      (g := fun z : ℝ => (f z - E_f) ^ 2)
    simpa [Var_f, g, hE] using this

  -- Identify `Fin 1 → ℝ × ℝ` with `ℝ × ℝ` and transport the correlated expectation.
  let e2 : (Fin 1 → ℝ × ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ × ℝ)
  have hμ2 :
      MeasurePreserving e2 (MeasureTheory.Measure.pi (fun _ : Fin 1 => bivariateGaussian ρ))
        (bivariateGaussian ρ) := by
    change MeasurePreserving (fun f : Fin 1 → ℝ × ℝ => f 0)
      (MeasureTheory.Measure.pi (fun _ : Fin 1 => bivariateGaussian ρ)) (bivariateGaussian ρ)
    exact MeasureTheory.measurePreserving_piUnique (fun _ : Fin 1 => bivariateGaussian ρ)
  have hCov :
      gaussianExpectation (n := 1) ρ (fun x y => g x * g y) - (∫ x : Fin 1 → ℝ, g x ∂(gaussianPi 1)) ^ 2 =
        Cov_ρ := by
    -- Unfold `gaussianExpectation` and use `e2` to reduce to `bivariateGaussian ρ`.
    have hE2 :
        gaussianExpectation (n := 1) ρ (fun x y => g x * g y) =
          ∫ xy : ℝ × ℝ, f xy.1 * f xy.2 ∂(bivariateGaussian ρ) := by
      have hcomp :
          (fun xy : Fin 1 → ℝ × ℝ =>
              g (fun i => (xy i).1) * g (fun i => (xy i).2)) =
            fun xy : Fin 1 → ℝ × ℝ => (fun p : ℝ × ℝ => f p.1 * f p.2) (e2 xy) := by
        funext xy
        simp [g, e, e2]
      have h_int :=
        MeasureTheory.MeasurePreserving.integral_comp (h₁ := hμ2) (h₂ := e2.measurableEmbedding)
          (g := fun p : ℝ × ℝ => f p.1 * f p.2)
      have h_exp :
          gaussianExpectation (n := 1) ρ (fun x y => g x * g y) =
            ∫ xy : Fin 1 → ℝ × ℝ, (fun p : ℝ × ℝ => f p.1 * f p.2) (e2 xy) ∂
              (MeasureTheory.Measure.pi (fun _ : Fin 1 => bivariateGaussian ρ)) := by
        simp [Gaussian.gaussianExpectation, hcomp]
      exact h_exp.trans h_int
    simp [Cov_ρ, hE2, hE]

  -- Apply the `n = 1` multivariate statement to `g` and rewrite back.
  have h_main :=
    covariance_correlated_le_rho_variance (n := 1) g hg_L2 ρ hρ
  have h_main' :
      gaussianExpectation (n := 1) ρ (fun x y => g x * g y) -
          (∫ x : Fin 1 → ℝ, g x ∂(gaussianPi 1)) ^ 2 ≤
        ρ * ∫ x : Fin 1 → ℝ, (g x - ∫ y : Fin 1 → ℝ, g y ∂(gaussianPi 1)) ^ 2 ∂(gaussianPi 1) := by
    simpa using h_main
  have hL :
      gaussianExpectation (n := 1) ρ (fun x y => g x * g y) -
          (∫ x : Fin 1 → ℝ, g x ∂(gaussianPi 1)) ^ 2 =
        Cov_ρ := by
    simpa using hCov
  have hR :
      ρ * ∫ x : Fin 1 → ℝ, (g x - ∫ y : Fin 1 → ℝ, g y ∂(gaussianPi 1)) ^ 2 ∂(gaussianPi 1) =
        ρ * Var_f := by
    simp [hVar]
  have :
      Cov_ρ ≤ ρ * Var_f := by
    simpa [hL, hR] using h_main'
  simpa using this

/-! ## Coordinate-wise version for gradients -/

/-- Coordinatewise correlation decay: for `g : Fin n → (ℝⁿ → ℝ)` with each `g i ∈ L²(γₙ)` and
`0 < ρ < 1`, `∑ᵢ Cov_ρ(gᵢ(X), gᵢ(Y)) ≤ ρ · ∑ᵢ Var(gᵢ(X))`.
-/
lemma sum_covariance_correlated_le_rho_sum_variance
    (g : Fin n → (Fin n → ℝ) → ℝ)
    (hg_L2 : ∀ i, MemLp (g i) 2 (gaussianPi n))
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) :
    let μ := gaussianPi n
    let E_gi := fun i => ∫ x, g i x ∂μ
    let Var_gi := fun i => ∫ x, (g i x - E_gi i)^2 ∂μ
    let Cov_ρ_gi := fun i =>
      gaussianExpectation ρ (fun x y => g i x * g i y) - (E_gi i)^2
    ∑ i : Fin n, Cov_ρ_gi i ≤ ρ * ∑ i : Fin n, Var_gi i := by
  -- Sum of individual correlation decay inequalities
  intro μ E_gi Var_gi Cov_ρ_gi
  have h_each : ∀ i, Cov_ρ_gi i ≤ ρ * Var_gi i := fun i =>
    covariance_correlated_le_rho_variance (g i) (hg_L2 i) ρ hρ
  calc ∑ i : Fin n, Cov_ρ_gi i ≤ ∑ i : Fin n, ρ * Var_gi i :=
          Finset.sum_le_sum (fun i _ => h_each i)
    _ = ρ * ∑ i : Fin n, Var_gi i := (Finset.mul_sum Finset.univ (fun i => Var_gi i) ρ).symm

/-!
## Correlated gradient energy controls the gradient variance
-/

/-- For `g : Fin n → (ℝⁿ → ℝ)` with each `g i ∈ L²(γₙ)` (plus integrability of the squares and
products under the correlated coupling) and `0 < ρ < 1`,

`E_ρ[∑ᵢ (gᵢ(X) - gᵢ(Y))²] ≥ 2(1 - ρ) ∑ᵢ Var(gᵢ)`.

The proof shows `E_ρ[∑ᵢ (gᵢ(X) - gᵢ(Y))²] = 2 ∑ᵢ Var(gᵢ) - 2 ∑ᵢ Cov_ρ(gᵢ(X), gᵢ(Y))` and applies
`sum_covariance_correlated_le_rho_sum_variance`. This is the inequality used in Section 6 of
Mossel–Neeman to deduce a small variance of `∇v` from a small correlated gradient-difference
energy.
-/

lemma gradEnergy_ge_two_mul_one_sub_rho_mul_varianceSum
    (g : Fin n → (Fin n → ℝ) → ℝ)
    (hg_L2 : ∀ i, MemLp (g i) 2 (gaussianPi n))
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (h_int_fstSq :
      ∀ i : Fin n,
        Integrable
          (fun xy : Fin n → ℝ × ℝ => (g i (fun j => (xy j).1)) ^ 2)
          (Measure.pi (fun _ : Fin n => bivariateGaussian ρ)))
    (h_int_sndSq :
      ∀ i : Fin n,
        Integrable
          (fun xy : Fin n → ℝ × ℝ => (g i (fun j => (xy j).2)) ^ 2)
          (Measure.pi (fun _ : Fin n => bivariateGaussian ρ)))
    (h_int_prod :
      ∀ i : Fin n,
        Integrable
          (fun xy : Fin n → ℝ × ℝ =>
            (g i (fun j => (xy j).1)) * (g i (fun j => (xy j).2)))
          (Measure.pi (fun _ : Fin n => bivariateGaussian ρ)))
    (h_int_diffSq :
      ∀ i : Fin n,
        Integrable
          (fun xy : Fin n → ℝ × ℝ =>
            (g i (fun j => (xy j).1) - g i (fun j => (xy j).2)) ^ 2)
          (Measure.pi (fun _ : Fin n => bivariateGaussian ρ)))
    :
    let μ := gaussianPi n
    let E_gi : Fin n → ℝ := fun i => ∫ x, g i x ∂μ
    let Var_gi : Fin n → ℝ := fun i => ∫ x, (g i x - E_gi i) ^ 2 ∂μ
    let VarSum : ℝ := ∑ i : Fin n, Var_gi i
    gaussianExpectation (n := n) ρ (fun x y => ∑ i : Fin n, (g i x - g i y) ^ 2) ≥
      2 * (1 - ρ) * VarSum := by
  classical
  intro μ E_gi Var_gi VarSum

  have hρabs : |ρ| < 1 := by
    have : ρ < 1 := hρ.2
    have : -1 < ρ := by linarith [hρ.1]
    exact abs_lt.2 ⟨this, hρ.2⟩

  have hCov_le :
      (∑ i : Fin n, (gaussianExpectation (n := n) ρ (fun x y => g i x * g i y) - (E_gi i) ^ 2))
        ≤ ρ * VarSum := by
    simpa [μ, E_gi, Var_gi, VarSum] using
      (sum_covariance_correlated_le_rho_sum_variance (n := n) (g := g) hg_L2 ρ hρ)

  -- The correlated bivariate Gaussian has standard Gaussian marginals, hence
  -- `E_ρ[h(X)] = E[h]` and `E_ρ[h(Y)] = E[h]`.
  have hExp_fst :
      ∀ (h : (Fin n → ℝ) → ℝ),
        Integrable h μ →
          gaussianExpectation (n := n) ρ (fun x _y => h x) = ∫ x, h x ∂μ := by
    intro h hh_int
    -- Unfold `gaussianExpectation` to an integral over `π_i bivariateGaussian(ρ)`.
    simp only [gaussianExpectation]
    let μρ : MeasureTheory.Measure (Fin n → ℝ × ℝ) :=
      MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
    let projFst : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).1
    have h_proj_meas : Measurable projFst := by
      simpa [projFst] using
        (Measurable.of_eval (fun i => measurable_fst.comp (measurable_pi_apply i)))
    have h_fst_map : μρ.map projFst = gaussianPi n := by
      have h_ae : ∀ i : Fin n, AEMeasurable (Prod.fst : ℝ × ℝ → ℝ) (bivariateGaussian ρ) :=
        fun _ => measurable_fst.aemeasurable
      have h0 :
          μρ.map projFst =
            MeasureTheory.Measure.pi
              (fun _ : Fin n => Measure.map Prod.fst (bivariateGaussian ρ)) := by
        simpa [μρ, projFst] using
          (MeasureTheory.Measure.pi_map_pi (μ := fun _ : Fin n => bivariateGaussian ρ) h_ae)
      calc
        μρ.map projFst =
            MeasureTheory.Measure.pi
              (fun _ : Fin n => Measure.map Prod.fst (bivariateGaussian ρ)) := h0
        _ = _root_.gaussianPi n := by
          change
            MeasureTheory.Measure.pi
              (fun _ : Fin n => Measure.map Prod.fst (bivariateGaussian ρ)) =
            MeasureTheory.Measure.pi (fun _ : Fin n => gaussianReal 0 1)
          congr 1
          funext _i
          rw [← MeasureTheory.Measure.fst]
          exact bivariateGaussian_fst_marginal ρ
    have h_h_meas : MeasureTheory.AEStronglyMeasurable h (μρ.map projFst) := by
      simpa [h_fst_map] using hh_int.aestronglyMeasurable
    have :=
      (MeasureTheory.integral_map (μ := μρ) h_proj_meas.aemeasurable (f := h) h_h_meas)
    simpa [μρ, projFst, h_fst_map] using this.symm

  have hExp_snd :
      ∀ (h : (Fin n → ℝ) → ℝ),
        Integrable h μ →
          gaussianExpectation (n := n) ρ (fun _x y => h y) = ∫ x, h x ∂μ := by
    intro h hh_int
    simp only [gaussianExpectation]
    let μρ : MeasureTheory.Measure (Fin n → ℝ × ℝ) :=
      MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
    let projSnd : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).2
    have h_proj_meas : Measurable projSnd := by
      simpa [projSnd] using
        (Measurable.of_eval (fun i => measurable_snd.comp (measurable_pi_apply i)))
    have h_snd_map : μρ.map projSnd = gaussianPi n := by
      have h_ae : ∀ i : Fin n, AEMeasurable (Prod.snd : ℝ × ℝ → ℝ) (bivariateGaussian ρ) :=
        fun _ => measurable_snd.aemeasurable
      have h0 :
          μρ.map projSnd =
            MeasureTheory.Measure.pi
              (fun _ : Fin n => Measure.map Prod.snd (bivariateGaussian ρ)) := by
        simpa [μρ, projSnd] using
          (MeasureTheory.Measure.pi_map_pi (μ := fun _ : Fin n => bivariateGaussian ρ) h_ae)
      calc
        μρ.map projSnd =
            MeasureTheory.Measure.pi
              (fun _ : Fin n => Measure.map Prod.snd (bivariateGaussian ρ)) := h0
        _ = _root_.gaussianPi n := by
          change
            MeasureTheory.Measure.pi
              (fun _ : Fin n => Measure.map Prod.snd (bivariateGaussian ρ)) =
            MeasureTheory.Measure.pi (fun _ : Fin n => gaussianReal 0 1)
          congr 1
          funext _i
          rw [← MeasureTheory.Measure.snd]
          exact bivariateGaussian_snd_marginal ρ (by
            rw [abs_of_pos hρ.1]
            exact hρ.2.le)
    have h_h_meas : MeasureTheory.AEStronglyMeasurable h (μρ.map projSnd) := by
      simpa [h_snd_map] using hh_int.aestronglyMeasurable
    have :=
      (MeasureTheory.integral_map (μ := μρ) h_proj_meas.aemeasurable (f := h) h_h_meas)
    simpa [μρ, projSnd, h_snd_map] using this.symm

  -- Expand the correlated energy and rewrite everything in terms of `Var_gi` and covariances.
  have hD_eq :
      gaussianExpectation (n := n) ρ (fun x y => ∑ i : Fin n, (g i x - g i y) ^ 2) =
        2 * VarSum -
          2 * ∑ i : Fin n, (gaussianExpectation (n := n) ρ (fun x y => g i x * g i y) - (E_gi i) ^ 2) := by
    -- Work coordinatewise, then sum.
    have h_each :
        ∀ i : Fin n,
          gaussianExpectation (n := n) ρ (fun x y => (g i x - g i y) ^ 2) =
            2 * Var_gi i - 2 * (gaussianExpectation (n := n) ρ (fun x y => g i x * g i y) - (E_gi i) ^ 2) := by
      intro i
      -- Expand the square and take expectations.
      have h_int_sq : Integrable (fun x : Fin n → ℝ => (g i x) ^ 2) μ :=
        (hg_L2 i).integrable_sq
      have hEx2 :
          gaussianExpectation (n := n) ρ (fun x _y => (g i x) ^ 2) = ∫ x, (g i x) ^ 2 ∂μ :=
        hExp_fst (fun x => (g i x) ^ 2) h_int_sq
      have hEy2 :
          gaussianExpectation (n := n) ρ (fun _x y => (g i y) ^ 2) = ∫ x, (g i x) ^ 2 ∂μ :=
        hExp_snd (fun x => (g i x) ^ 2) h_int_sq
      -- Expand `(a-b)^2 = a^2 + b^2 - 2ab` at the integral level.
      have h2 :
          gaussianExpectation (n := n) ρ (fun x y => (g i x - g i y) ^ 2) =
            gaussianExpectation (n := n) ρ (fun x y => (g i x) ^ 2) +
              gaussianExpectation (n := n) ρ (fun x y => (g i y) ^ 2) -
              2 * gaussianExpectation (n := n) ρ (fun x y => g i x * g i y) := by
        -- Unfold to integrals over the bivariate Gaussian product measure and use linearity.
        simp only [gaussianExpectation]
        let μρ : MeasureTheory.Measure (Fin n → ℝ × ℝ) :=
          MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
        let xOf : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy j => (xy j).1
        let yOf : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy j => (xy j).2
        have hpt :
            (fun xy : Fin n → ℝ × ℝ => (g i (xOf xy) - g i (yOf xy)) ^ 2) =
              fun xy : Fin n → ℝ × ℝ =>
                (g i (xOf xy)) ^ 2 + (g i (yOf xy)) ^ 2 - 2 * ((g i (xOf xy)) * (g i (yOf xy))) := by
          funext xy
          ring
        have h_int1 : Integrable (fun xy : Fin n → ℝ × ℝ => (g i (xOf xy)) ^ 2) μρ := by
          simpa [μρ, xOf] using h_int_fstSq i
        have h_int2 : Integrable (fun xy : Fin n → ℝ × ℝ => (g i (yOf xy)) ^ 2) μρ := by
          simpa [μρ, yOf] using h_int_sndSq i
        have h_int3 : Integrable (fun xy : Fin n → ℝ × ℝ => (g i (xOf xy)) * (g i (yOf xy))) μρ := by
          simpa [μρ, xOf, yOf] using h_int_prod i
        have h_int :
            Integrable
              (fun xy : Fin n → ℝ × ℝ =>
                (g i (xOf xy)) ^ 2 + (g i (yOf xy)) ^ 2 - 2 * ((g i (xOf xy)) * (g i (yOf xy)))) μρ := by
          exact (h_int1.add h_int2).sub (h_int3.const_mul 2)
        have :
            (∫ xy : Fin n → ℝ × ℝ, (g i (xOf xy) - g i (yOf xy)) ^ 2 ∂μρ) =
              (∫ xy : Fin n → ℝ × ℝ,
                    (g i (xOf xy)) ^ 2 + (g i (yOf xy)) ^ 2 - 2 * ((g i (xOf xy)) * (g i (yOf xy))) ∂μρ) := by
          simp [hpt]
        -- `∫ (a + b - 2c) = ∫ a + ∫ b - 2 * ∫ c`.
        have hR :
            (∫ xy : Fin n → ℝ × ℝ,
                (g i (xOf xy)) ^ 2 + (g i (yOf xy)) ^ 2 - 2 * ((g i (xOf xy)) * (g i (yOf xy))) ∂μρ)
              =
              (∫ xy : Fin n → ℝ × ℝ, (g i (xOf xy)) ^ 2 ∂μρ) +
                (∫ xy : Fin n → ℝ × ℝ, (g i (yOf xy)) ^ 2 ∂μρ) -
                2 * (∫ xy : Fin n → ℝ × ℝ, (g i (xOf xy)) * (g i (yOf xy)) ∂μρ) := by
          have h_add : Integrable (fun xy : Fin n → ℝ × ℝ => (g i (xOf xy)) ^ 2 + (g i (yOf xy)) ^ 2) μρ :=
            h_int1.add h_int2
          calc
            (∫ xy : Fin n → ℝ × ℝ,
                (g i (xOf xy)) ^ 2 + (g i (yOf xy)) ^ 2 - 2 * ((g i (xOf xy)) * (g i (yOf xy))) ∂μρ)
                =
                (∫ xy : Fin n → ℝ × ℝ,
                    (g i (xOf xy)) ^ 2 + (g i (yOf xy)) ^ 2 ∂μρ) -
                  (∫ xy : Fin n → ℝ × ℝ, 2 * ((g i (xOf xy)) * (g i (yOf xy))) ∂μρ) := by
                    simpa [sub_eq_add_neg, add_assoc] using
                      (MeasureTheory.integral_sub h_add (h_int3.const_mul 2))
            _ =
                ((∫ xy : Fin n → ℝ × ℝ, (g i (xOf xy)) ^ 2 ∂μρ) +
                  (∫ xy : Fin n → ℝ × ℝ, (g i (yOf xy)) ^ 2 ∂μρ)) -
                  (2 * (∫ xy : Fin n → ℝ × ℝ, (g i (xOf xy)) * (g i (yOf xy)) ∂μρ)) := by
                    have hsum :
                        (∫ xy : Fin n → ℝ × ℝ, (g i (xOf xy)) ^ 2 + (g i (yOf xy)) ^ 2 ∂μρ) =
                          (∫ xy : Fin n → ℝ × ℝ, (g i (xOf xy)) ^ 2 ∂μρ) +
                            (∫ xy : Fin n → ℝ × ℝ, (g i (yOf xy)) ^ 2 ∂μρ) := by
                      simpa using (MeasureTheory.integral_add h_int1 h_int2)
                    have hconst :
                        (∫ xy : Fin n → ℝ × ℝ, (2 : ℝ) * ((g i (xOf xy)) * (g i (yOf xy))) ∂μρ) =
                          (2 : ℝ) * (∫ xy : Fin n → ℝ × ℝ, (g i (xOf xy)) * (g i (yOf xy)) ∂μρ) := by
                      simpa using
                        (MeasureTheory.integral_const_mul (μ := μρ) (2 : ℝ)
                          (fun xy : Fin n → ℝ × ℝ => (g i (xOf xy)) * (g i (yOf xy))))
                    simp [hsum, hconst]
            _ =
                (∫ xy : Fin n → ℝ × ℝ, (g i (xOf xy)) ^ 2 ∂μρ) +
                  (∫ xy : Fin n → ℝ × ℝ, (g i (yOf xy)) ^ 2 ∂μρ) -
                  2 * (∫ xy : Fin n → ℝ × ℝ, (g i (xOf xy)) * (g i (yOf xy)) ∂μρ) := by
                    ring
        simpa [μρ, xOf, yOf, hR] using this.trans hR
      -- Convert `∫ (g i)^2` into `Var_gi + (E_gi)^2`.
      have hVar_id :
          Var_gi i = (∫ x, (g i x) ^ 2 ∂μ) - (E_gi i) ^ 2 := by
        have : MeasureTheory.IsProbabilityMeasure μ := by
          simpa [μ] using (inferInstance : MeasureTheory.IsProbabilityMeasure (gaussianPi n))
        have h_int_g : Integrable (g i) μ :=
          ((hg_L2 i).integrable (q := (2 : ENNReal)) (hq1 := by norm_num))
        have h_int_g2 : Integrable (fun x : Fin n → ℝ => (g i x) ^ 2) μ := (hg_L2 i).integrable_sq
        have h_int_mul : Integrable (fun x : Fin n → ℝ => (2 * E_gi i) * g i x) μ :=
          (h_int_g.const_mul (2 * E_gi i))
        have h_int1 : Integrable (fun x : Fin n → ℝ => (g i x) ^ 2 - (2 * E_gi i) * g i x) μ :=
          h_int_g2.sub h_int_mul
        have hsq_ae :
            (fun x : Fin n → ℝ => (g i x - E_gi i) ^ 2) =ᵐ[μ]
              fun x => ((g i x) ^ 2 - (2 * E_gi i) * g i x) + (E_gi i) ^ 2 := by
          refine Filter.Eventually.of_forall ?_
          intro x
          ring
        calc
          Var_gi i = ∫ x : Fin n → ℝ, (g i x - E_gi i) ^ 2 ∂μ := by simp [Var_gi]
          _ = ∫ x : Fin n → ℝ, ((g i x) ^ 2 - (2 * E_gi i) * g i x) + (E_gi i) ^ 2 ∂μ :=
                MeasureTheory.integral_congr_ae hsq_ae
          _ = (∫ x : Fin n → ℝ, ((g i x) ^ 2 - (2 * E_gi i) * g i x) ∂μ) + (E_gi i) ^ 2 := by
                simpa using
                  (MeasureTheory.integral_add h_int1 (MeasureTheory.integrable_const ((E_gi i) ^ 2)))
          _ = ((∫ x : Fin n → ℝ, (g i x) ^ 2 ∂μ) - ∫ x : Fin n → ℝ, (2 * E_gi i) * g i x ∂μ) +
                (E_gi i) ^ 2 := by
                simpa using (by
                  have := (MeasureTheory.integral_sub h_int_g2 h_int_mul)
                  exact this)
          _ = ((∫ x : Fin n → ℝ, (g i x) ^ 2 ∂μ) - (2 * E_gi i) * (∫ x : Fin n → ℝ, g i x ∂μ)) +
                (E_gi i) ^ 2 := by
                have hconst :
                    (∫ x : Fin n → ℝ, (2 * E_gi i) * g i x ∂μ) =
                      (2 * E_gi i) * (∫ x : Fin n → ℝ, g i x ∂μ) :=
                  MeasureTheory.integral_const_mul (μ := μ) (2 * E_gi i) (g i)
                simp [hconst]
          _ = ((∫ x : Fin n → ℝ, (g i x) ^ 2 ∂μ) - (2 * E_gi i) * (E_gi i)) + (E_gi i) ^ 2 := by
                simp [E_gi]
          _ = (∫ x : Fin n → ℝ, (g i x) ^ 2 ∂μ) - (E_gi i) ^ 2 := by ring
      -- Now substitute `∫ g^2 = Var + (Eg)^2` into `h2` and rearrange.
      calc
        gaussianExpectation (n := n) ρ (fun x y => (g i x - g i y) ^ 2)
            = gaussianExpectation (n := n) ρ (fun x y => (g i x) ^ 2) +
                gaussianExpectation (n := n) ρ (fun x y => (g i y) ^ 2) -
                2 * gaussianExpectation (n := n) ρ (fun x y => g i x * g i y) := h2
        _ = 2 * (∫ x, (g i x) ^ 2 ∂μ) -
                2 * gaussianExpectation (n := n) ρ (fun x y => g i x * g i y) := by
              linarith [hEx2, hEy2]
        _ = 2 * (Var_gi i + (E_gi i) ^ 2) -
              2 * (gaussianExpectation (n := n) ρ (fun x y => g i x * g i y)) := by
              have : (∫ x, (g i x) ^ 2 ∂μ) = Var_gi i + (E_gi i) ^ 2 := by linarith [hVar_id]
              simp [this, mul_add, add_assoc, add_comm, sub_eq_add_neg]
        _ = 2 * Var_gi i - 2 * (gaussianExpectation (n := n) ρ (fun x y => g i x * g i y) - (E_gi i) ^ 2) := by
              ring

    -- Sum the coordinatewise identities.
    have hsum0 :
        gaussianExpectation (n := n) ρ (fun x y => ∑ i : Fin n, (g i x - g i y) ^ 2) =
          ∑ i : Fin n, gaussianExpectation (n := n) ρ (fun x y => (g i x - g i y) ^ 2) := by
      simp only [gaussianExpectation]
      -- Exchange `Finset.sum` with the integral (requires integrability of each summand).
      let μρ : MeasureTheory.Measure (Fin n → ℝ × ℝ) :=
        MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
      have h_int :
          ∀ i ∈ (Finset.univ : Finset (Fin n)),
            MeasureTheory.Integrable
              (fun xy : Fin n → ℝ × ℝ =>
                ((g i (fun j => (xy j).1)) - g i (fun j => (xy j).2)) ^ 2) μρ := by
        intro i _hi
        simpa [μρ] using h_int_diffSq i
      have hsum :=
        (MeasureTheory.integral_finsetSum (μ := μρ)
          (s := (Finset.univ : Finset (Fin n)))
          (f := fun (i : Fin n) (xy : Fin n → ℝ × ℝ) =>
            ((g i (fun j => (xy j).1)) - g i (fun j => (xy j).2)) ^ 2) h_int)
      simpa [μρ, Finset.sum_apply, sub_eq_add_neg, pow_two, Finset.sum_add_distrib] using hsum

    -- Substitute the coordinatewise identity and normalize the algebra.
    calc
      gaussianExpectation (n := n) ρ (fun x y => ∑ i : Fin n, (g i x - g i y) ^ 2)
          = ∑ i : Fin n, gaussianExpectation (n := n) ρ (fun x y => (g i x - g i y) ^ 2) := hsum0
      _ = ∑ i : Fin n,
            (2 * Var_gi i - 2 * (gaussianExpectation (n := n) ρ (fun x y => g i x * g i y) - (E_gi i) ^ 2)) := by
            refine Finset.sum_congr rfl ?_
            intro i _hi
            exact h_each i
      _ = 2 * VarSum -
            2 * ∑ i : Fin n, (gaussianExpectation (n := n) ρ (fun x y => g i x * g i y) - (E_gi i) ^ 2) := by
            let CovTerm : Fin n → ℝ :=
              fun i => gaussianExpectation (n := n) ρ (fun x y => g i x * g i y) - (E_gi i) ^ 2
            have :
                (∑ i : Fin n, (2 * Var_gi i - 2 * CovTerm i)) =
                  (∑ i : Fin n, (2 * Var_gi i)) - (∑ i : Fin n, (2 * CovTerm i)) := by
              simp [Finset.sum_sub_distrib]
            calc
              (∑ i : Fin n, (2 * Var_gi i - 2 * (gaussianExpectation (n := n) ρ (fun x y => g i x * g i y) - (E_gi i) ^ 2)))
                  = (∑ i : Fin n, (2 * Var_gi i - 2 * CovTerm i)) := by
                        simp [CovTerm]
              _ = (∑ i : Fin n, (2 * Var_gi i)) - (∑ i : Fin n, (2 * CovTerm i)) := this
              _ = 2 * (∑ i : Fin n, Var_gi i) - 2 * (∑ i : Fin n, CovTerm i) := by
                    simp [Finset.mul_sum]
              _ = 2 * VarSum - 2 * (∑ i : Fin n, CovTerm i) := by simp [VarSum]
              _ = 2 * VarSum -
                    2 * ∑ i : Fin n, (gaussianExpectation (n := n) ρ (fun x y => g i x * g i y) - (E_gi i) ^ 2) := by
                    simp [CovTerm]

  -- Finish: `D = 2*VarSum - 2*CovSum ≥ 2*(1-ρ)*VarSum` using `CovSum ≤ ρ*VarSum`.
  have h1mρ : 0 ≤ 1 - ρ := by linarith [hρ.2]
  calc
    gaussianExpectation (n := n) ρ (fun x y => ∑ i : Fin n, (g i x - g i y) ^ 2)
        = 2 * VarSum -
            2 * ∑ i : Fin n, (gaussianExpectation (n := n) ρ (fun x y => g i x * g i y) - (E_gi i) ^ 2) := hD_eq
    _ ≥ 2 * VarSum - 2 * (ρ * VarSum) := by
          have hmul :
              -2 * (ρ * VarSum) ≤ -2 *
                (∑ i : Fin n, (gaussianExpectation (n := n) ρ (fun x y => g i x * g i y) - (E_gi i) ^ 2)) := by
            exact mul_le_mul_of_nonpos_left hCov_le (by norm_num)
          linarith
    _ = 2 * (1 - ρ) * VarSum := by ring

end

end Gaussian.RobustBorell
