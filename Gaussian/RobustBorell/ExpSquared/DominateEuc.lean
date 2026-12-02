import Gaussian.RobustBorell.ExpSquared.ExpMomentIntegrable
import Gaussian.RobustBorell.Lipschitz.ExpMomentEuc
import Gaussian.Isoperimetry.Euclidean.Space

/-!
# Lipschitz domination for exponential-moment integrability (Euclidean norm)

This file is the Euclidean analogue of `Gaussian.RobustBorell.ExpSquared.Dominate`. If
`v : ℝⁿ → ℝ` is `L`-Lipschitz for the Euclidean metric (that is, on `GaussianSpaceEuc n` via
`ofLp`), then

`(v x - v y)² ≤ L² ∑ᵢ (xᵢ - yᵢ)²`,

so `exp(β (v x - v y)² / (1-ρ))` is dominated by a Gaussian quadratic form in the coordinate
differences, which is integrable when `4βL² < 1` (`integrable_exp_mul_lipschitz_euc_diff_sq`).
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open _root_.MeasureTheory ProbabilityTheory Real
open Classical

noncomputable section

section Pointwise

variable {n : ℕ}

/-- If `v` is `L`-Lipschitz for the Euclidean metric, then `(v x - v y)² ≤ L² ∑ᵢ (xᵢ - yᵢ)²`. -/
lemma sq_sub_le_lipschitz_euc_mul_sum_sq
    (v : (Fin n → ℝ) → ℝ) (L : ℝ) (hL0 : 0 ≤ L)
    (hv_lip_euc : LipschitzWith ⟨L, hL0⟩ (fun x : GaussianSpaceEuc n => v x.ofLp))
    (x y : Fin n → ℝ) :
    (v x - v y) ^ 2 ≤ (L ^ 2) * (∑ i : Fin n, (x i - y i) ^ 2) := by
  -- Start from the Euclidean Lipschitz bound.
  have hv :
      |v x - v y| ≤ L * dist (WithLp.toLp (p := 2) x) (WithLp.toLp (p := 2) y) := by
    -- `hv_lip_euc` is on `GaussianSpaceEuc n`; evaluate it at `toLp x, toLp y`.
    have hv_nn :
        ‖(fun z : GaussianSpaceEuc n => v z.ofLp) (WithLp.toLp (p := 2) x) -
            (fun z : GaussianSpaceEuc n => v z.ofLp) (WithLp.toLp (p := 2) y)‖ ≤
          ((⟨L, hL0⟩ : NNReal) : ℝ) *
            dist (WithLp.toLp (p := 2) x) (WithLp.toLp (p := 2) y) :=
      hv_lip_euc.norm_sub_le (WithLp.toLp (p := 2) x) (WithLp.toLp (p := 2) y)
    simpa [Real.norm_eq_abs, WithLp.ofLp_toLp] using hv_nn

  have hsq :
      (v x - v y) ^ 2 ≤ (L * dist (WithLp.toLp (p := 2) x) (WithLp.toLp (p := 2) y)) ^ 2 := by
    have hB : 0 ≤ L * dist (WithLp.toLp (p := 2) x) (WithLp.toLp (p := 2) y) :=
      mul_nonneg hL0 dist_nonneg
    have hv' : |v x - v y| ≤ |L * dist (WithLp.toLp (p := 2) x) (WithLp.toLp (p := 2) y)| := by
      simpa [abs_of_nonneg hB] using hv
    have := (sq_le_sq).2 hv'
    simpa [pow_two, abs_mul, abs_of_nonneg hL0, abs_of_nonneg dist_nonneg] using this

  -- Identify the squared Euclidean distance as the sum of squares.
  have hdist_sq :
      (dist (WithLp.toLp (p := 2) x) (WithLp.toLp (p := 2) y)) ^ 2 =
        ∑ i : Fin n, (x i - y i) ^ 2 := by
    have hsum_sq_nonneg : 0 ≤ ∑ i : Fin n, (x i - y i) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hdist :
        dist (WithLp.toLp (p := 2) x) (WithLp.toLp (p := 2) y) =
          Real.sqrt (∑ i : Fin n, (x i - y i) ^ 2) := by
      -- `euclideanSpace_dist_eq_sqrt_sum_sq` is the exact coordinate formula.
      simpa using
        (Gaussian.euclideanSpace_dist_eq_sqrt_sum_sq
          (x := (WithLp.toLp (p := 2) x)) (y := (WithLp.toLp (p := 2) y)))
    calc
      (dist (WithLp.toLp (p := 2) x) (WithLp.toLp (p := 2) y)) ^ 2
          = (Real.sqrt (∑ i : Fin n, (x i - y i) ^ 2)) ^ 2 := by simp [hdist]
      _ = ∑ i : Fin n, (x i - y i) ^ 2 := by
            simpa using (Real.sq_sqrt hsum_sq_nonneg)

  calc
    (v x - v y) ^ 2 ≤ (L * dist (WithLp.toLp (p := 2) x) (WithLp.toLp (p := 2) y)) ^ 2 := hsq
    _ = (L ^ 2) * (dist (WithLp.toLp (p := 2) x) (WithLp.toLp (p := 2) y)) ^ 2 := by ring_nf
    _ = (L ^ 2) * (∑ i : Fin n, (x i - y i) ^ 2) := by simp [hdist_sq]

lemma exp_mul_sq_lipschitz_euc_sub_le_exp_mul_sum_sq
    (ρ β : ℝ) (hρ : 0 < ρ ∧ ρ < 1) (hβ : 0 ≤ β)
    (v : (Fin n → ℝ) → ℝ) (L : ℝ) (hL0 : 0 ≤ L)
    (hv_lip_euc : LipschitzWith ⟨L, hL0⟩ (fun x : GaussianSpaceEuc n => v x.ofLp))
    (x y : Fin n → ℝ) :
    Real.exp (β * (v x - v y) ^ 2 / (1 - ρ)) ≤
      Real.exp ((β * (L ^ 2)) * (∑ i : Fin n, (x i - y i) ^ 2) / (1 - ρ)) := by
  have hden_pos : 0 < 1 - ρ := sub_pos.2 hρ.2
  have hsq_le :
      (v x - v y) ^ 2 ≤ (L ^ 2) * (∑ i : Fin n, (x i - y i) ^ 2) :=
    sq_sub_le_lipschitz_euc_mul_sum_sq (n := n) (v := v) (L := L) hL0 hv_lip_euc x y
  have hexp_le :
      β * (v x - v y) ^ 2 / (1 - ρ) ≤ (β * (L ^ 2)) * (∑ i : Fin n, (x i - y i) ^ 2) / (1 - ρ) := by
    have hmul :
        β * (v x - v y) ^ 2 ≤ β * (L ^ 2 * (∑ i : Fin n, (x i - y i) ^ 2)) :=
      mul_le_mul_of_nonneg_left hsq_le hβ
    have := div_le_div_of_nonneg_right hmul hden_pos.le
    simpa [mul_assoc, mul_left_comm, mul_comm] using this
  exact Real.exp_le_exp.2 hexp_le

end Pointwise

section Integrability

variable {n : ℕ} {ρ β : ℝ}

/-- For `0 < ρ < 1`, `v` `L`-Lipschitz for the Euclidean metric, `β ≥ 0` and `4βL² < 1`,
`exp(β (v(X) - v(Y))² / (1-ρ))` is integrable under the `ρ`-correlated Gaussian pair. -/
lemma integrable_exp_mul_lipschitz_euc_diff_sq
    (hρ : 0 < ρ ∧ ρ < 1)
    (v : (Fin n → ℝ) → ℝ) (L : ℝ) (hL : 0 < L)
    (hv_lip_euc : LipschitzWith ⟨L, hL.le⟩ (fun x : GaussianSpaceEuc n => v x.ofLp))
    (hβ : 0 ≤ β) (hβL : 4 * (β * L ^ 2) < 1) :
    Integrable
      (fun xy : Fin n → ℝ × ℝ =>
        Real.exp (β * (v (fun i => (xy i).1) - v (fun i => (xy i).2)) ^ 2 / (1 - ρ)))
      (Measure.pi (fun _ : Fin n => bivariateGaussian ρ)) := by
  classical
  let μbiv : Measure (Fin n → ℝ × ℝ) := Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
  have hdom :
      Integrable
        (fun xy : Fin n → ℝ × ℝ =>
          Real.exp ((β * (L ^ 2)) * (∑ i : Fin n, ((xy i).1 - (xy i).2) ^ 2) / (1 - ρ)))
        μbiv := by
    -- This is the integrability of the Gaussian quadratic form in coordinate differences.
    have hβL' : 2 * (β * L ^ 2) < 1 / 2 := by nlinarith
    have := Gaussian.RobustBorell.integrable_exp_mul_sum_diff_sq_pi (ρ := ρ) (hρ := hρ) (n := n) (c := β * L ^ 2) hβL'
    simpa [μbiv, mul_assoc, mul_left_comm, mul_comm] using this
  have hmeas :
      AEStronglyMeasurable
        (fun xy : Fin n → ℝ × ℝ =>
          Real.exp (β * (v (fun i => (xy i).1) - v (fun i => (xy i).2)) ^ 2 / (1 - ρ))) μbiv := by
    have hv_meas : Measurable v :=
      DerivativeLowerBound.measurable_of_lipschitz_euc (n := n) v L hL hv_lip_euc
    have hm :
        Measurable (fun xy : Fin n → ℝ × ℝ =>
          Real.exp (β * (v (fun i => (xy i).1) - v (fun i => (xy i).2)) ^ 2 / (1 - ρ))) := by
      fun_prop
    exact hm.aestronglyMeasurable
  refine Integrable.mono' hdom hmeas ?_
  refine Filter.Eventually.of_forall ?_
  intro xy
  have h0 :
      0 ≤ Real.exp (β * (v (fun i => (xy i).1) - v (fun i => (xy i).2)) ^ 2 / (1 - ρ)) :=
    Real.exp_nonneg _
  have hle :=
    exp_mul_sq_lipschitz_euc_sub_le_exp_mul_sum_sq (n := n) (ρ := ρ) (β := β) hρ hβ
      (v := v) (L := L) hL.le hv_lip_euc (x := fun i => (xy i).1) (y := fun i => (xy i).2)
  simpa [Real.norm_eq_abs, abs_of_nonneg h0] using hle

end Integrability

end

end Gaussian.RobustBorell
