import Gaussian.RobustBorell.ExpSquared.ExpMomentIntegrable
import Mathlib.Analysis.Normed.Group.Constructions

/-!
# Lipschitz domination for exponential-moment integrability (sup norm)

This file deduces integrability of

`exp(β * (v(X) - v(Y))² / (1 - ρ))`

under the correlated Gaussian, for `L`-Lipschitz `v` with `4βL² < 1`
(`integrable_exp_mul_lipschitz_diff_sq`), from integrability of a Gaussian quadratic form in the
coordinate differences `X - Y`, via the pointwise bound
`(v x - v y)² ≤ L² ∑ᵢ (xᵢ - yᵢ)²`.

Here the norm on `Fin n → ℝ` is the sup norm (`Pi.norm_def`), so
`dist x y = ‖x - y‖ = supᵢ |xᵢ - yᵢ|` and `(dist x y)² ≤ ∑ᵢ (xᵢ - yᵢ)²`. The Euclidean version is
in `Gaussian.RobustBorell.ExpSquared.DominateEuc`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open _root_.MeasureTheory ProbabilityTheory Real

noncomputable section

section Pointwise

variable {n : ℕ}

lemma pi_norm_sq_le_sum_sq (f : Fin n → ℝ) :
    ‖f‖ ^ 2 ≤ ∑ i : Fin n, (f i) ^ 2 := by
  classical
  cases n with
  | zero =>
      -- Everything is zero on the empty index type.
      have hf : f = 0 := by
        funext i
        exact Fin.elim0 i
      simp [hf]
  | succ n =>
      -- Choose an index attaining the sup in the definition of the sup norm.
      let s : NNReal := Finset.univ.sup fun i : Fin (Nat.succ n) => ‖f i‖₊
      have huniv : (Finset.univ : Finset (Fin (Nat.succ n))).Nonempty := Finset.univ_nonempty
      obtain ⟨i0, hi0, hsup⟩ :
          ∃ i0, i0 ∈ (Finset.univ : Finset (Fin (Nat.succ n))) ∧
            s = ‖f i0‖₊ := by
        simpa [s] using
          (Finset.exists_mem_eq_sup (s := (Finset.univ : Finset (Fin (Nat.succ n)))) huniv
            (fun i => ‖f i‖₊))
      have hnorm :
          ‖f‖ = ‖f i0‖ := by
        have : ‖f‖ = (s : ℝ) := by
          simpa [s] using (Pi.norm_def (f := f))
        have hsup' :
            (s : ℝ) = ‖f i0‖ := by
          simpa using congrArg (fun x : NNReal => (x : ℝ)) hsup
        simp [this, hsup']
      have hle_sum : (f i0) ^ 2 ≤ ∑ i : Fin (Nat.succ n), (f i) ^ 2 := by
        simpa [pow_two] using
          (Finset.single_le_sum (f := fun i : Fin (Nat.succ n) => (f i) ^ 2)
            (fun i _hi => sq_nonneg (f i)) (by simp))
      have : ‖f‖ ^ 2 = (f i0) ^ 2 := by
        simp [hnorm, Real.norm_eq_abs, pow_two]
      exact this.le.trans hle_sum

lemma dist_sq_le_sum_sq (x y : Fin n → ℝ) :
    (dist x y) ^ 2 ≤ ∑ i : Fin n, (x i - y i) ^ 2 := by
  -- `dist x y = ‖x - y‖` and then apply `pi_norm_sq_le_sum_sq`.
  simpa [dist_eq_norm, sub_eq_add_neg, Pi.sub_apply] using
    (pi_norm_sq_le_sum_sq (n := n) (f := x - y))

lemma sq_sub_le_lipschitz_mul_sum_sq
    (v : (Fin n → ℝ) → ℝ) (L : ℝ) (hL0 : 0 ≤ L)
    (hv_lip : LipschitzWith ⟨L, hL0⟩ v) (x y : Fin n → ℝ) :
  (v x - v y) ^ 2 ≤ (L ^ 2) * (∑ i : Fin n, (x i - y i) ^ 2) := by
  have hv : |v x - v y| ≤ L * dist x y := by
    have hv_nn :
        ‖v x - v y‖ ≤ ((⟨L, hL0⟩ : NNReal) : ℝ) * dist x y :=
      hv_lip.norm_sub_le x y
    simpa [Real.norm_eq_abs] using hv_nn
  have hsq : (v x - v y) ^ 2 ≤ (L * dist x y) ^ 2 := by
    have hB : 0 ≤ L * dist x y := mul_nonneg hL0 dist_nonneg
    have hv' : |v x - v y| ≤ |L * dist x y| := by
      simpa [abs_of_nonneg hB] using hv
    have := (sq_le_sq).2 hv'
    simpa [pow_two, abs_mul, abs_of_nonneg hL0, abs_of_nonneg dist_nonneg] using this
  -- Expand `(L*dist)^2` and use the `dist_sq_le_sum_sq` bound.
  have hdist : (dist x y) ^ 2 ≤ ∑ i : Fin n, (x i - y i) ^ 2 :=
    dist_sq_le_sum_sq (n := n) x y
  calc
    (v x - v y) ^ 2 ≤ (L * dist x y) ^ 2 := hsq
    _ = (L ^ 2) * (dist x y) ^ 2 := by ring_nf
    _ ≤ (L ^ 2) * (∑ i : Fin n, (x i - y i) ^ 2) := by
          gcongr

lemma exp_mul_sq_lipschitz_sub_le_exp_mul_sum_sq
    (ρ β : ℝ) (hρ : 0 < ρ ∧ ρ < 1) (hβ : 0 ≤ β)
    (v : (Fin n → ℝ) → ℝ) (L : ℝ) (hL0 : 0 ≤ L)
    (hv_lip : LipschitzWith ⟨L, hL0⟩ v) (x y : Fin n → ℝ) :
    Real.exp (β * (v x - v y) ^ 2 / (1 - ρ)) ≤
      Real.exp ((β * (L ^ 2)) * (∑ i : Fin n, (x i - y i) ^ 2) / (1 - ρ)) := by
  have hden_pos : 0 < 1 - ρ := sub_pos.2 hρ.2
  have hsq_le :
      (v x - v y) ^ 2 ≤ (L ^ 2) * (∑ i : Fin n, (x i - y i) ^ 2) :=
    sq_sub_le_lipschitz_mul_sum_sq (n := n) (v := v) (L := L) hL0 hv_lip x y
  have hexp_le :
      β * (v x - v y) ^ 2 / (1 - ρ) ≤ (β * (L ^ 2)) * (∑ i : Fin n, (x i - y i) ^ 2) / (1 - ρ) := by
    have hmul :
        β * (v x - v y) ^ 2 ≤ β * (L ^ 2 * (∑ i : Fin n, (x i - y i) ^ 2)) := by
      exact mul_le_mul_of_nonneg_left hsq_le hβ
    -- divide by a positive denominator
    have := div_le_div_of_nonneg_right hmul hden_pos.le
    simpa [mul_assoc, mul_left_comm, mul_comm] using this
  exact Real.exp_le_exp.2 hexp_le

end Pointwise

section Integrability

variable {n : ℕ} {ρ β : ℝ}

/-- For `0 < ρ < 1` and `4βL² < 1`, `exp(βL² ∑ᵢ (Xᵢ - Yᵢ)² / (1-ρ))` is integrable under the
`ρ`-correlated Gaussian pair `(X, Y)` on `ℝⁿ × ℝⁿ`. -/
lemma integrable_exp_mul_sum_sq_coordDiff
    (hρ : 0 < ρ ∧ ρ < 1)
    (L : ℝ) (hβL : 4 * (β * L ^ 2) < 1) :
    Integrable
      (fun xy : Fin n → ℝ × ℝ =>
        Real.exp ((β * (L ^ 2)) * (∑ i : Fin n, ((xy i).1 - (xy i).2) ^ 2) / (1 - ρ)))
      (Measure.pi (fun _ : Fin n => bivariateGaussian ρ)) := by
  have hβL' : 2 * (β * L ^ 2) < 1 / 2 := by nlinarith
  simpa [mul_assoc, mul_left_comm, mul_comm] using
    (Gaussian.RobustBorell.integrable_exp_mul_sum_diff_sq_pi (ρ := ρ) (hρ := hρ) (n := n) (c := β * L ^ 2) hβL')

/-- For `0 < ρ < 1`, `v` `L`-Lipschitz for the sup norm, `β ≥ 0` and `4βL² < 1`,
`exp(β (v(X) - v(Y))² / (1-ρ))` is integrable under the `ρ`-correlated Gaussian pair. -/
lemma integrable_exp_mul_lipschitz_diff_sq
    (hρ : 0 < ρ ∧ ρ < 1)
    (v : (Fin n → ℝ) → ℝ) (L : ℝ) (hL : 0 < L)
    (hv_lip : LipschitzWith ⟨L, hL.le⟩ v)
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
    simpa [μbiv] using
      (integrable_exp_mul_sum_sq_coordDiff (n := n) (ρ := ρ) (β := β) hρ L hβL)
  have hmeas :
      AEStronglyMeasurable
        (fun xy : Fin n → ℝ × ℝ =>
          Real.exp (β * (v (fun i => (xy i).1) - v (fun i => (xy i).2)) ^ 2 / (1 - ρ))) μbiv := by
    have hv_meas : Measurable v := hv_lip.continuous.measurable
    have hm : Measurable (fun xy : Fin n → ℝ × ℝ =>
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
    exp_mul_sq_lipschitz_sub_le_exp_mul_sum_sq (n := n) (ρ := ρ) (β := β) hρ hβ
      (v := v) (L := L) hL.le hv_lip (x := fun i => (xy i).1) (y := fun i => (xy i).2)
  simpa [Real.norm_eq_abs, abs_of_nonneg h0] using hle

end Integrability
end
end Gaussian.RobustBorell
