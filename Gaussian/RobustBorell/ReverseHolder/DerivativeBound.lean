import Gaussian.Borell.RtPath.FormulaHelpers
import Gaussian.RobustBorell.ReverseHolder.Helpers
import Boolean.Polynomial.InfluenceBounds
import Gaussian.NoiseStability.BooleanBridge
import Gaussian.Borell.HalfspaceIndicator
import Gaussian.OU.ViaNoiseOp
import Gaussian.Borell.CrossingCore
open Finset

namespace Gaussian.RobustBorell

open Classical
open BigOperators Real _root_.MeasureTheory

noncomputable section

/-!
# Reverse-Hölder step for the Borell derivative integrand

This file restates the abstract reverse-Hölder inequality
`Gaussian.RobustBorell.reverse_holder_integral_lower_bound_of_bound` in the correlated-Gaussian
expectation notation `gaussianExpectation`, for the weight `exp(-Q(v x, v y, ρ))` and the
gradient energy `∑ i, (∇v(x)_i - ∇v(y)_i)²` that appear in the derivative of the noise
stability along the Borell path (Mossel–Neeman, *Robust optimality of Gaussian noise stability*).

The bound on the exponential weight moment and the two `MemLp` integrability facts are
hypotheses of the theorem.
-/

namespace ReverseHolderDerivativeBound

variable {n : ℕ} {ρ r : ℝ}

/-- The product of `n` copies of the `ρ`-correlated bivariate Gaussian. -/
private abbrev μbiv (n : ℕ) (ρ : ℝ) : Measure (Fin n → ℝ × ℝ) :=
  Measure.pi (fun _ : Fin n => bivariateGaussian ρ)

/-- The first coordinates of a sample from `μbiv`. -/
private abbrev X (xy : Fin n → ℝ × ℝ) : Fin n → ℝ := fun i => (xy i).1
/-- The second coordinates of a sample from `μbiv`. -/
private abbrev Y (xy : Fin n → ℝ × ℝ) : Fin n → ℝ := fun i => (xy i).2

private lemma exp_rpow_neg_eq_exp_mul (Q a : ℝ) :
    (Real.exp (-Q)) ^ (-a) = Real.exp (a * Q) := by
  have hexp_pos : 0 < Real.exp (-Q) := Real.exp_pos _
  -- Expand `rpow` using `log(exp(-Q)) = -Q`.
  simp [Real.rpow_def_of_pos hexp_pos, Real.log_exp, mul_comm]

/-- Reverse-Hölder lower bound in `gaussianExpectation` form. For `0 < r < 1`, if the weight moment
`E[exp((r/(1-r)) Q(v x, v y, ρ))]` is at most `D`, then
`E[exp(-Q) · G] ≥ E[G^r]^(1/r) / D^((1-r)/r)`, where `G(x,y) = ∑ i, (∇v(x)_i - ∇v(y)_i)²`. -/
theorem reverse_holder_gaussianExpectation_lower_bound
    (v : (Fin n → ℝ) → ℝ) (ρ r : ℝ)
    (hr0 : 0 < r) (hr1 : r < 1)
    (D : ℝ)
    (h_weight :
      gaussianExpectation (n := n) ρ (fun x y =>
        Real.exp ((r / (1 - r)) * quadraticFormQ (v x) (v y) ρ)) ≤ D)
    -- Integrability of the two factors `(W G)^r ∈ L^{1/r}` and `W^{-r} ∈ L^{1/(1-r)}`.
    (h_memlp_f :
      MemLp
        (fun xy : Fin n → ℝ × ℝ =>
          (Real.exp (-quadraticFormQ (v (X xy)) (v (Y xy)) ρ) *
              (∑ i : Fin n, (gradient' v (X xy) i - gradient' v (Y xy) i) ^ 2)) ^ r)
        (ENNReal.ofReal (1 / r)) (μbiv n ρ))
    (h_memlp_g :
      MemLp
        (fun xy : Fin n → ℝ × ℝ =>
          (Real.exp (-quadraticFormQ (v (X xy)) (v (Y xy)) ρ)) ^ (-r))
        (ENNReal.ofReal (1 / (1 - r))) (μbiv n ρ)) :
    gaussianExpectation (n := n) ρ (fun x y =>
        Real.exp (-quadraticFormQ (v x) (v y) ρ) *
          (∑ i : Fin n, (gradient' v x i - gradient' v y i) ^ 2)) ≥
      (gaussianExpectation (n := n) ρ (fun x y =>
          (∑ i : Fin n, (gradient' v x i - gradient' v y i) ^ 2) ^ r)) ^ (1 / r) /
        D ^ ((1 - r) / r) := by
  classical
  let μ : Measure (Fin n → ℝ × ℝ) := μbiv n ρ

  -- The weight `W = exp(-Q)` and the nonnegative gradient energy `G`.
  let W : (Fin n → ℝ × ℝ) → ℝ :=
    fun xy => Real.exp (-quadraticFormQ (v (X xy)) (v (Y xy)) ρ)
  let G : (Fin n → ℝ × ℝ) → ℝ :=
    fun xy => ∑ i : Fin n, (gradient' v (X xy) i - gradient' v (Y xy) i) ^ 2

  have hW_pos : 0 ≤ᵐ[μ] W := by
    refine ae_of_all _ (fun xy => ?_)
    exact Real.exp_nonneg _
  have hG_nonneg : 0 ≤ᵐ[μ] G := by
    refine ae_of_all _ (fun _ => ?_)
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hW_ne0 : (∀ᵐ xy ∂μ, W xy ≠ 0) := by
    refine ae_of_all _ (fun xy => ?_)
    simp [W]

  have hC_le : (∫ xy, (W xy) ^ (-(r / (1 - r))) ∂μ) ≤ D := by
    -- Rewrite `W^{-r/(1-r)}` as `exp((r/(1-r))*Q)`, then unfold `gaussianExpectation`.
    have hrewrite :
        (∫ xy, (W xy) ^ (-(r / (1 - r))) ∂μ) =
          gaussianExpectation (n := n) ρ (fun x y =>
            Real.exp ((r / (1 - r)) * quadraticFormQ (v x) (v y) ρ)) := by
      -- pointwise, `(exp(-Q))^(-a) = exp(a Q)`
      have hpoint :
          (fun xy =>
              (W xy) ^ (-(r / (1 - r)))) =
            (fun xy =>
              Real.exp ((r / (1 - r)) * quadraticFormQ (v (X xy)) (v (Y xy)) ρ)) := by
        funext xy
        have := exp_rpow_neg_eq_exp_mul (Q := quadraticFormQ (v (X xy)) (v (Y xy)) ρ)
          (a := (r / (1 - r)))
        simpa [W, mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv, sub_eq_add_neg] using this
      have hpointInt :
          (∫ xy, (W xy) ^ (-(r / (1 - r))) ∂μ) =
            ∫ xy, Real.exp ((r / (1 - r)) * quadraticFormQ (v (X xy)) (v (Y xy)) ρ) ∂μ := by
        simpa using congrArg (fun F : (Fin n → ℝ × ℝ) → ℝ => ∫ xy, F xy ∂μ) hpoint
      change
        (∫ xy, (W xy) ^ (-(r / (1 - r))) ∂μ) =
          ∫ xy, Real.exp ((r / (1 - r)) * quadraticFormQ (v (X xy)) (v (Y xy)) ρ) ∂μ
      exact hpointInt
    simpa [hrewrite] using h_weight

  have hC_pos' : 0 < ∫ xy, (W xy) ^ (-(r / (1 - r))) ∂μ := by
    -- Rewrite `W^{-r/(1-r)}` as an exponential, then use `integral_exp_pos`.
    have hrewrite :
        (∫ xy, (W xy) ^ (-(r / (1 - r))) ∂μ) =
          ∫ xy, Real.exp ((r / (1 - r)) * quadraticFormQ (v (X xy)) (v (Y xy)) ρ) ∂μ := by
      have hpoint :
          (fun xy =>
              (W xy) ^ (-(r / (1 - r)))) =
            (fun xy =>
              Real.exp ((r / (1 - r)) * quadraticFormQ (v (X xy)) (v (Y xy)) ρ)) := by
        funext xy
        have := exp_rpow_neg_eq_exp_mul (Q := quadraticFormQ (v (X xy)) (v (Y xy)) ρ)
          (a := (r / (1 - r)))
        simpa [W, mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv, sub_eq_add_neg] using this
      simpa using congrArg (fun F : (Fin n → ℝ × ℝ) → ℝ => ∫ xy, F xy ∂μ) hpoint

    -- Integrability of the exponential integrand comes from `MemLp` on `W ^ (-r)`.
    have hexp_int :
        Integrable
          (fun xy : Fin n → ℝ × ℝ =>
            Real.exp ((r / (1 - r)) * quadraticFormQ (v (X xy)) (v (Y xy)) ρ)) μ := by
      -- `MemLp` gives integrability of `‖W ^ (-r)‖ ^ p.toReal`, which simplifies to the exponential.
      let p : ENNReal := ENNReal.ofReal (1 / (1 - r))
      have hp_ne0 : p ≠ 0 := by
        have : (0 : ℝ) < 1 / (1 - r) := by
          have : 0 < 1 - r := sub_pos.2 hr1
          exact one_div_pos.2 this
        have : ENNReal.ofReal (1 / (1 - r)) ≠ 0 := (ENNReal.ofReal_ne_zero_iff).2 this
        simpa [p] using this
      have hp_neTop : p ≠ (⊤ : ENNReal) := by
        simp [p]
      have hint :
          Integrable (fun xy : Fin n → ℝ × ℝ => |(W xy) ^ (-r)| ^ p.toReal) μ := by
        simpa [μ, W, p, Real.norm_eq_abs] using
          (h_memlp_g.integrable_norm_rpow hp_ne0 hp_neTop)
      have hpoint :
          (fun xy : Fin n → ℝ × ℝ => |(W xy) ^ (-r)| ^ p.toReal) =
            fun xy : Fin n → ℝ × ℝ =>
              Real.exp ((r / (1 - r)) * quadraticFormQ (v (X xy)) (v (Y xy)) ρ) := by
        funext xy
        have hposW : 0 < W xy := by
          dsimp [W]
          exact Real.exp_pos _
        have habs : |(W xy) ^ (-r)| = (W xy) ^ (-r) := by
          simp [abs_of_pos (Real.rpow_pos_of_pos hposW _)]
        have hpow : (W xy) ^ (-r) = Real.exp (r * quadraticFormQ (v (X xy)) (v (Y xy)) ρ) := by
          have := exp_rpow_neg_eq_exp_mul (Q := quadraticFormQ (v (X xy)) (v (Y xy)) ρ) (a := r)
          simpa [W, mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv, sub_eq_add_neg] using this
        have hp_toReal : p.toReal = 1 / (1 - r) := by
          have hx : 0 ≤ (1 / (1 - r) : ℝ) := by
            have : 0 < 1 - r := sub_pos.2 hr1
            exact one_div_nonneg.2 this.le
          simpa [p] using (ENNReal.toReal_ofReal hx)
        -- Avoid `simp` rewriting `exp (r * Q)` into `exp r ^ Q`; use `exp_mul` only in the needed direction.
        calc
          |(W xy) ^ (-r)| ^ p.toReal
              = ((W xy) ^ (-r)) ^ p.toReal := by simp [habs]
          _ = (Real.exp (r * quadraticFormQ (v (X xy)) (v (Y xy)) ρ)) ^ (1 / (1 - r)) := by
                simp [hpow, hp_toReal]
          _ = Real.exp ((r * quadraticFormQ (v (X xy)) (v (Y xy)) ρ) * (1 / (1 - r))) := by
                simpa using (Real.exp_mul (r * quadraticFormQ (v (X xy)) (v (Y xy)) ρ) (1 / (1 - r))).symm
          _ = Real.exp ((r / (1 - r)) * quadraticFormQ (v (X xy)) (v (Y xy)) ρ) := by
                simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
      simpa [hpoint] using hint

    have : NeZero μ := by
      refine ⟨by
        intro hμ0
        have : μ Set.univ = 0 := by simp [hμ0]
        have : (1 : ENNReal) = 0 := by simp [μ, μbiv] at this
        exact one_ne_zero this⟩

    have hpos_exp :
        0 < ∫ xy : Fin n → ℝ × ℝ,
            Real.exp ((r / (1 - r)) * quadraticFormQ (v (X xy)) (v (Y xy)) ρ) ∂μ :=
      (MeasureTheory.integral_exp_pos (μ := μ)
        (f := fun xy => (r / (1 - r)) * quadraticFormQ (v (X xy)) (v (Y xy)) ρ) hexp_int)

    simpa [hrewrite] using hpos_exp

  -- Apply the abstract reverse-Hölder inequality, then rewrite back to `gaussianExpectation`.
  have hbase :=
    Gaussian.RobustBorell.reverse_holder_integral_lower_bound_of_bound
      (μ := μ) (W := W) (G := G) (r := r)
      hr0 hr1 hW_pos hG_nonneg hW_ne0
      (by simpa [W, G] using h_memlp_f)
      (by simpa [W] using h_memlp_g)
      hC_pos' hC_le

  change (∫ xy, W xy * G xy ∂μ) ≥ (∫ xy, G xy ^ r ∂μ) ^ (1 / r) / D ^ ((1 - r) / r)
  exact hbase

end ReverseHolderDerivativeBound

end

end Gaussian.RobustBorell
