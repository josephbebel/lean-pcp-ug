import Gaussian.NoiseOp.Basic
import Gaussian.Measure.Basic
import Gaussian.Bivariate.Moments
import Gaussian.Linear.MultilinearParseval
import Slice.Harmonic.Gaussian.Measure
import Mathlib.Probability.Independence.Integration

/-!
# The noise operator on multilinear polynomials

For `z ~ γⁿ` and any `ρ, σ`, `E[∏_{i∈S} (ρ x_i + σ z_i)] = ρ^{|S|} ∏_{i∈S} x_i`
(`Multilinear.integral_prod_affine_pi`). Consequently `gaussianNoiseOp n ρ` acts on a
multilinear polynomial by multiplying the coefficient of each monomial `x^S` by `ρ^{|S|}`
(`MultilinearPoly.gaussianNoiseOp_eval_eq_eval_scaleByCard`).
-/

open Finset

namespace Gaussian

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

namespace Multilinear

variable {n : ℕ}

/-- Each coordinate of a standard Gaussian vector has mean zero: `E[z i] = 0` under `γⁿ`. -/
lemma integral_pi_apply_gaussianPi (i : Fin n) :
    ∫ z : Fin n → ℝ, z i ∂(gaussianPi n) = 0 := by
  classical
  -- Reduce to the 1D Gaussian mean using `integral_comp_eval`.
  have h :=
    (MeasureTheory.integral_comp_eval (μ := fun _ : Fin n => gaussianReal 0 1) (i := i)
      (f := fun t : ℝ => t) (hf := measurable_id.aestronglyMeasurable))
  simpa [gaussianPi] using h.trans gaussianReal_mean

/-- Products of affine coordinate functions `z ↦ ∏_{i∈S} (ρ x_i + σ z_i)` are integrable
under `γⁿ`. -/
lemma integrable_prod_affine_pi (S : Finset (Fin n)) (ρ σ : ℝ) (x : Fin n → ℝ) :
    Integrable (fun z : Fin n → ℝ => ∏ i ∈ S, (ρ * x i + σ * z i)) (gaussianPi n) := by
  classical
  -- Expand the product into a finite sum of monomials.
  have hprod_add :
      (fun z : Fin n → ℝ => ∏ i ∈ S, (ρ * x i + σ * z i)) =
        fun z : Fin n → ℝ =>
          ∑ t ∈ S.powerset, (∏ i ∈ t, (ρ * x i)) * ∏ i ∈ S \ t, (σ * z i) := by
    funext z
    simpa using
      (Finset.prod_add (f := fun i : Fin n => ρ * x i) (g := fun i : Fin n => σ * z i) S)
  have hInt_sum :
      Integrable
          (fun z : Fin n → ℝ =>
            ∑ t ∈ S.powerset, (∏ i ∈ t, (ρ * x i)) * ∏ i ∈ S \ t, (σ * z i))
          (gaussianPi n) := by
    refine MeasureTheory.integrable_finsetSum (μ := gaussianPi n) (s := S.powerset)
      (f := fun t z => (∏ i ∈ t, (ρ * x i)) * ∏ i ∈ S \ t, (σ * z i)) ?_
    intro t ht
    have hmono :
        Integrable (fun z : Fin n → ℝ => ∏ i ∈ (S \ t), z i) (gaussianPi n) :=
      Gaussian.Multilinear.integrable_monomial (n := n) (S \ t)
    have hscale :
        (fun z : Fin n → ℝ => ∏ i ∈ S \ t, (σ * z i)) =
          fun z : Fin n → ℝ => (σ ^ (S \ t).card) * ∏ i ∈ (S \ t), z i := by
      funext z
      calc
        (∏ i ∈ S \ t, (σ * z i)) =
            (∏ i ∈ S \ t, (σ : ℝ)) * ∏ i ∈ S \ t, z i := by
              simpa [mul_assoc, mul_left_comm, mul_comm] using
                (Finset.prod_mul_distrib (s := S \ t) (f := fun _i : Fin n => (σ : ℝ))
                  (g := fun i : Fin n => z i))
        _ = (σ ^ (S \ t).card) * ∏ i ∈ S \ t, z i := by
              simp
    have hint :
        Integrable (fun z : Fin n → ℝ => ∏ i ∈ S \ t, (σ * z i)) (gaussianPi n) := by
      -- A constant multiple of a Gaussian monomial is integrable.
      simpa [hscale, mul_assoc, mul_left_comm, mul_comm] using
        hmono.const_mul (σ ^ (S \ t).card)
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      hint.const_mul (∏ i ∈ t, (ρ * x i))
  simpa [hprod_add] using hInt_sum

/-- The integral of a product of affine coordinate functions under `γⁿ`: since the
coordinates are independent and centered,

`E[∏_{i∈S} (ρ x_i + σ z_i)] = ρ^{|S|} ∏_{i∈S} x_i`.
-/
lemma integral_prod_affine_pi (S : Finset (Fin n)) (ρ σ : ℝ) (x : Fin n → ℝ) :
    ∫ z : Fin n → ℝ, (∏ i ∈ S, (ρ * x i + σ * z i)) ∂(gaussianPi n) =
      ρ ^ S.card * ∏ i ∈ S, x i := by
  classical
  -- Write the product as a product over all of `Fin n` with factor `1` off `S`, so that
  -- independence of the coordinates (`iIndepFun`) applies.
  let g : Fin n → (Fin n → ℝ) → ℝ :=
    fun i z => if i ∈ S then ρ * x i + σ * z i else 1
  have hprod :
      (fun z : Fin n → ℝ => ∏ i : Fin n, g i z) =
        fun z : Fin n → ℝ => ∏ i ∈ S, (ρ * x i + σ * z i) := by
    funext z
    -- `∏ i, if i ∈ S then f i else 1 = ∏ i ∈ S, f i`.
    simp [g]
  -- Independence of coordinates under `gaussianPi n`.
  let μCoord : Fin n → Measure ℝ := fun _ : Fin n => gaussianReal 0 1
  have hIndZ :
      ProbabilityTheory.iIndepFun (fun i : Fin n => fun z : Fin n → ℝ => z i) (gaussianPi n) := by
    have h :=
      (ProbabilityTheory.iIndepFun_pi (μ := μCoord)
        (X := fun _i : Fin n => (id : ℝ → ℝ))
        (mX := fun _i => (measurable_id : Measurable (id : ℝ → ℝ)).aemeasurable))
    simpa [gaussianPi, μCoord] using h
  have hIndg : ProbabilityTheory.iIndepFun g (gaussianPi n) := by
    -- `g i` is a measurable function of the single coordinate `z i`.
    refine (ProbabilityTheory.iIndepFun.comp (μ := gaussianPi n) hIndZ
      (fun i : Fin n => fun t : ℝ => if i ∈ S then ρ * x i + σ * t else 1) ?_)
    intro i
    by_cases hi : i ∈ S
    · simp [hi]
      fun_prop
    · simp [hi]
  have h_meas_g : ∀ i : Fin n, AEStronglyMeasurable (g i) (gaussianPi n) := by
    intro i
    have : Measurable (g i) := by
      by_cases hi : i ∈ S
      · simp [g, hi]
        fun_prop
      · simp [g, hi]
    exact this.aestronglyMeasurable
  have h_int_prod :
      ∫ z : Fin n → ℝ, ∏ i : Fin n, g i z ∂(gaussianPi n) =
        ∏ i : Fin n, ∫ z : Fin n → ℝ, g i z ∂(gaussianPi n) := by
    simpa using (ProbabilityTheory.iIndepFun.integral_fun_prod_eq_prod_integral (μ := gaussianPi n)
      (X := g) hIndg h_meas_g)
  -- Compute each 1D integral (either `1` or `ρ * x i`).
  have h_int_g :
      ∀ i : Fin n,
        (∫ z : Fin n → ℝ, g i z ∂(gaussianPi n)) = if i ∈ S then ρ * x i else 1 := by
    intro i
    by_cases hi : i ∈ S
    · -- Directly compute using linearity and the centeredness `E[z i] = 0`.
      have hint_i : Integrable (fun z : Fin n → ℝ => z i) (gaussianPi n) := by
        simpa [gaussianPi] using
          (MeasureTheory.integrable_comp_eval (μ := fun _ : Fin n => gaussianReal 0 1) (i := i)
            (f := id) integrable_id_gaussianReal)
      have hint_lin : Integrable (fun z : Fin n → ℝ => σ * z i) (gaussianPi n) := hint_i.const_mul σ
      have hint_const : Integrable (fun _z : Fin n → ℝ => ρ * x i) (gaussianPi n) :=
        integrable_const (ρ * x i)
      have hint_add :
          (∫ z : Fin n → ℝ, (ρ * x i + σ * z i) ∂(gaussianPi n)) =
            (∫ z : Fin n → ℝ, (ρ * x i) ∂(gaussianPi n)) +
              (∫ z : Fin n → ℝ, σ * z i ∂(gaussianPi n)) := by
        simpa using (MeasureTheory.integral_add hint_const hint_lin)
      have hconst :
          (∫ _z : Fin n → ℝ, (ρ * x i) ∂(gaussianPi n)) = ρ * x i := by
        simp [MeasureTheory.integral_const]
      have hlin :
          (∫ z : Fin n → ℝ, σ * z i ∂(gaussianPi n)) = σ * (∫ z : Fin n → ℝ, z i ∂(gaussianPi n)) := by
        simpa [mul_assoc] using
          (integral_const_mul σ (fun z : Fin n → ℝ => z i) (μ := gaussianPi n))
      have hgi :
          (∫ z : Fin n → ℝ, g i z ∂(gaussianPi n)) =
            ∫ z : Fin n → ℝ, (ρ * x i + σ * z i) ∂(gaussianPi n) := by
        simp [g, hi]
      rw [hgi, hint_add, hconst, hlin, integral_pi_apply_gaussianPi (n := n) (i := i)]
      simp [hi]
    · -- If `i ∉ S`, the integrand is constantly `1`.
      simp [g, hi]
  have h_rhs :
      (∏ i : Fin n, ∫ z : Fin n → ℝ, g i z ∂(gaussianPi n)) =
        ρ ^ S.card * ∏ i ∈ S, x i := by
    simp only [h_int_g]
    -- `∏ i, if i ∈ S then ρ*x i else 1 = ∏ i ∈ S, ρ*x i`.
    have hcollapse :
        (∏ i : Fin n, if i ∈ S then ρ * x i else 1) = ∏ i ∈ S, ρ * x i := by
      simp
    rw [hcollapse]
    -- `∏ i ∈ S, ρ * x i = ρ^|S| * ∏ i ∈ S, x i`.
    refine Finset.induction_on S (by simp) ?_
    intro a s ha hs
    simp [ha, hs, pow_succ, mul_assoc, mul_left_comm, mul_comm]
  calc
    ∫ z : Fin n → ℝ, (∏ i ∈ S, (ρ * x i + σ * z i)) ∂(gaussianPi n)
        = ∫ z : Fin n → ℝ, (∏ i : Fin n, g i z) ∂(gaussianPi n) := by
            simp [hprod]
    _ = ∏ i : Fin n, ∫ z : Fin n → ℝ, g i z ∂(gaussianPi n) := h_int_prod
    _ = ρ ^ S.card * ∏ i ∈ S, x i := h_rhs

end Multilinear

namespace MultilinearPoly
open Boolean Slice

variable {n : ℕ}

/-- `gaussianNoiseOp` acts diagonally on multilinear polynomials: `U_ρ p = scaleByCard ρ p`,
i.e. the coefficient of each monomial `x^S` is multiplied by `ρ^{|S|}`.

This is the multilinear-polynomial analogue of `U_ρ H_α = ρ^{|α|} H_α` for Hermite
polynomials. -/
lemma gaussianNoiseOp_eval_eq_eval_scaleByCard (p : MultilinearPoly n) (ρ : ℝ) (x : Fin n → ℝ) :
    gaussianNoiseOp n ρ (fun y : Fin n → ℝ => p.eval y) x =
      (MultilinearPoly.scaleByCard ρ p).eval x := by
  classical
  set σ : ℝ := Real.sqrt (1 - ρ ^ 2)
  have h_int_sum :
      (∫ z : Fin n → ℝ,
            (∑ S : Finset (Fin n), p.coeff S * ∏ i ∈ S, (ρ * x i + σ * z i))
          ∂(gaussianPi n)) =
        ∑ S : Finset (Fin n),
          (∫ z : Fin n → ℝ, p.coeff S * ∏ i ∈ S, (ρ * x i + σ * z i) ∂(gaussianPi n)) := by
    have hInt :
        ∀ S : Finset (Fin n),
          Integrable (fun z : Fin n → ℝ => p.coeff S * ∏ i ∈ S, (ρ * x i + σ * z i))
            (gaussianPi n) := by
      intro S
      have hIntProd :
          Integrable (fun z : Fin n → ℝ => ∏ i ∈ S, (ρ * x i + σ * z i)) (gaussianPi n) :=
        Gaussian.Multilinear.integrable_prod_affine_pi (n := n) (S := S) (ρ := ρ) (σ := σ) (x := x)
      simpa [mul_assoc] using hIntProd.const_mul (p.coeff S)
    -- Swap the integral and the finite sum.
    simpa [MultilinearPoly.eval, gaussianPi] using
      (MeasureTheory.integral_finsetSum (μ := gaussianPi n)
        (s := (Finset.univ : Finset (Finset (Fin n))))
        (f := fun S z => p.coeff S * ∏ i ∈ S, (ρ * x i + σ * z i))
        (fun S _ => hInt S))
  -- Evaluate each term with the affine-product integral.
  have hterm :
      ∀ S : Finset (Fin n),
        (∫ z : Fin n → ℝ, p.coeff S * ∏ i ∈ S, (ρ * x i + σ * z i) ∂(gaussianPi n)) =
          (ρ ^ S.card * p.coeff S) * ∏ i ∈ S, x i := by
    intro S
    have hIntProd :
        Integrable (fun z : Fin n → ℝ => ∏ i ∈ S, (ρ * x i + σ * z i)) (gaussianPi n) := by
      exact Gaussian.Multilinear.integrable_prod_affine_pi (n := n) (S := S) (ρ := ρ) (σ := σ) (x := x)
    have hIntCoeff : Integrable (fun z : Fin n → ℝ => p.coeff S * ∏ i ∈ S, (ρ * x i + σ * z i))
        (gaussianPi n) := hIntProd.const_mul (p.coeff S)
    have :
        (∫ z : Fin n → ℝ, p.coeff S * ∏ i ∈ S, (ρ * x i + σ * z i) ∂(gaussianPi n)) =
          p.coeff S *
            (∫ z : Fin n → ℝ, ∏ i ∈ S, (ρ * x i + σ * z i) ∂(gaussianPi n)) := by
      simpa [mul_assoc] using (integral_const_mul (p.coeff S)
        (fun z : Fin n → ℝ => ∏ i ∈ S, (ρ * x i + σ * z i)) (μ := gaussianPi n))
    rw [this, Gaussian.Multilinear.integral_prod_affine_pi (n := n) (S := S) (ρ := ρ) (σ := σ)
      (x := x)]
    ring
  -- Restate `h_int_sum` and `hterm` with `Measure.pi`, the measure in `gaussianNoiseOp`.
  have h_int_sum_pi :
      (∫ z : Fin n → ℝ,
            (∑ S : Finset (Fin n), p.coeff S * ∏ i ∈ S, (ρ * x i + σ * z i))
          ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)) =
        ∑ S : Finset (Fin n),
          (∫ z : Fin n → ℝ, p.coeff S * ∏ i ∈ S, (ρ * x i + σ * z i)
            ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)) := by
    simpa [gaussianPi] using h_int_sum
  have hterm_pi :
      ∀ S : Finset (Fin n),
        (∫ z : Fin n → ℝ, p.coeff S * ∏ i ∈ S, (ρ * x i + σ * z i)
            ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)) =
          (ρ ^ S.card * p.coeff S) * ∏ i ∈ S, x i := by
    intro S
    simpa [gaussianPi] using (hterm S)
  calc
    gaussianNoiseOp n ρ (fun y : Fin n → ℝ => p.eval y) x =
        ∫ z : Fin n → ℝ,
          (∑ S : Finset (Fin n), p.coeff S * ∏ i ∈ S, (ρ * x i + σ * z i))
            ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
          simp [gaussianNoiseOp, MultilinearPoly.eval, σ, mul_comm]
    _ = ∑ S : Finset (Fin n),
          (∫ z : Fin n → ℝ, p.coeff S * ∏ i ∈ S, (ρ * x i + σ * z i)
            ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)) := by
          exact h_int_sum_pi
    _ = ∑ S : Finset (Fin n), (ρ ^ S.card * p.coeff S) * ∏ i ∈ S, x i := by
          refine Finset.sum_congr rfl ?_
          intro S hS
          simp [hterm_pi (S := S)]
    _ = (MultilinearPoly.scaleByCard ρ p).eval x := by
          simp [MultilinearPoly.eval, MultilinearPoly.scaleByCard, mul_comm]

end MultilinearPoly

end

end Gaussian
