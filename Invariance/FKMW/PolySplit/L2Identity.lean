import Invariance.FKMW.CubeGaussian.Swap.Basic
import Invariance.FKMW.CubeGaussian.Moments.Basic
import Invariance.FKMW.CubeGaussian.Moments.ReplaceOn
import Invariance.FKMW.CubeGaussian.Lindeberg.PolySplitDerivative
import ForMathlib.Probability.IndependentMonomials
import ForMathlib.Probability.IndependenceIntegrability
open Finset

/-!
# `L²` identities for `polySplitB` on the hybrid space

`L²` (Parseval-type) identities on the common cube/Gaussian space, used in the `2 → 4` moment
argument for the Lindeberg replacement. A *stage* `s` is the hybrid vector `replaceOn X Y s`:
Gaussian on the coordinates in `s`, standardized uniform bits elsewhere.

* `integral_eval_sq_eq_sum_coeff_sq_of_iIndepFun_mean0_var1`: for independent coordinates of
  mean `0` and variance `1`, `E[q(Z)²] = ∑_S q.coeff S ²`;
* `integral_eval_sq_replaceOn_half_eq_sum_coeff_sq`: the same identity at every stage at `p = 1/2`;
* `integral_polySplitB_sq_replaceOn_half_eq_sum_discreteDerivativePoly_coeff_sq`: writing
  `polySplitB poly k` as the evaluation of `discreteDerivativePoly poly k`, its stage second moment
  is the sum of the squared coefficients of the derivative.
-/

namespace Invariance.FKMW
open Boolean ForMathlib

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace CubeGaussian

variable {n : ℕ}

lemma integral_replaceOn_coord_eq_zero_half (s : Finset (Fin n)) (i : Fin n) :
    ∫ ω : Ω n,
      LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω
      ∂(μΩ (n := n) (1 / 2 : ℝ)) = 0 := by
  by_cases hi : i ∈ s
  · have hfun :
        (fun ω : Ω n =>
            LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω) =
          fun ω : Ω n => (ω i).2 := by
      funext ω
      simp [LindebergTelescope.replaceOn, hi, Y]
    rw [hfun]
    simpa [μΩ] using
      (integral_gaussCoord_eq_zero (n := n) (p0 := (1 / 2 : ℝ))
        (by norm_num) (by norm_num) i)
  · simpa [μΩ] using
      (integral_replaceOn_eq_zero_of_not_mem (n := n) (p0 := (1 / 2 : ℝ))
        (by norm_num) (by norm_num) s i hi)

lemma integral_replaceOn_coord_sq_eq_one_half (s : Finset (Fin n)) (i : Fin n) :
    ∫ ω : Ω n,
      (LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω) ^ (2 : ℕ)
      ∂(μΩ (n := n) (1 / 2 : ℝ)) = 1 := by
  by_cases hi : i ∈ s
  · have hfun :
        (fun ω : Ω n =>
            (LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω) ^ (2 : ℕ)) =
          fun ω : Ω n => ((ω i).2) ^ (2 : ℕ) := by
      funext ω
      simp [LindebergTelescope.replaceOn, hi, Y]
    rw [hfun]
    simpa [μΩ] using
      (integral_gaussCoord_sq_eq_one (n := n) (p0 := (1 / 2 : ℝ))
        (by norm_num) (by norm_num) i)
  · simpa [μΩ] using
      (integral_replaceOn_sq_eq_one_of_not_mem (n := n) (p0 := (1 / 2 : ℝ))
        (by norm_num) (by norm_num) s i hi)

end CubeGaussian

section GenericL2

variable {α : Type*} [MeasurableSpace α]
variable (μ : MeasureTheory.Measure α)
variable [MeasureTheory.IsProbabilityMeasure μ]
variable {n : ℕ}

/-- Parseval for multilinear polynomials in independent random variables: if `Z₁, …, Zₙ` are
independent with mean `0` and second moment `1`, then `E[q(Z)²] = ∑_S (q.coeff S)²`. -/
lemma integral_eval_sq_eq_sum_coeff_sq_of_iIndepFun_mean0_var1
    (p : MultilinearPoly n)
    (Z : Fin n → α → ℝ)
    (hZ_meas : ∀ i, Measurable (Z i))
    (hZ_indep : ProbabilityTheory.iIndepFun Z μ)
    (h_mean0 : ∀ i, ∫ ω, Z i ω ∂μ = 0)
    (h_var1 : ∀ i, ∫ ω, (Z i ω) ^ (2 : ℕ) ∂μ = 1) :
    ∫ ω, (p.eval (fun i => Z i ω)) ^ (2 : ℕ) ∂μ
      = ∑ S : Finset (Fin n), (p.coeff S) ^ (2 : ℕ) := by
  let mon : Finset (Fin n) → α → ℝ := fun S ω => ∏ i ∈ S, Z i ω
  have hZ_sq_int : ∀ i : Fin n, MeasureTheory.Integrable (fun ω => (Z i ω) ^ (2 : ℕ)) μ := by
    intro i
    exact integrable_sq_of_integral_pos (μ := μ) (hc_pos := by norm_num) (h_eq := h_var1 i)
  have hprod_int :
      ∀ S : Finset (Fin n), MeasureTheory.Integrable (fun ω => ∏ i ∈ S, Z i ω) μ := by
    intro S
    exact integrable_finset_prod_of_iIndepFun μ Z hZ_indep hZ_meas hZ_sq_int S
  have hprod_sq_int :
      ∀ S : Finset (Fin n), MeasureTheory.Integrable (fun ω => (∏ i ∈ S, Z i ω) ^ (2 : ℕ)) μ := by
    intro S
    exact integrable_sq_finset_prod_of_iIndepFun μ Z hZ_indep hZ_meas hZ_sq_int S
  have hmon_meas :
      ∀ S : Finset (Fin n), Measurable (fun ω => ∏ i ∈ S, Z i ω) := by
    intro S
    exact Finset.measurable_prod S (fun i _ => hZ_meas i)
  have hscaled_meas :
      ∀ S : Finset (Fin n), Measurable (fun ω => p.coeff S * ∏ i ∈ S, Z i ω) := by
    intro S
    exact measurable_const.mul (hmon_meas S)
  have hterm_int :
      ∀ S T : Finset (Fin n),
        MeasureTheory.Integrable (fun ω =>
          (p.coeff S * ∏ i ∈ S, Z i ω) * (p.coeff T * ∏ i ∈ T, Z i ω)) μ := by
    intro S T
    have hS_sq :
        MeasureTheory.Integrable (fun ω => (p.coeff S * ∏ i ∈ S, Z i ω) ^ (2 : ℕ)) μ := by
      convert (hprod_sq_int S).const_mul ((p.coeff S) ^ (2 : ℕ)) using 1 with ω
      ring_nf
    have hT_sq :
        MeasureTheory.Integrable (fun ω => (p.coeff T * ∏ i ∈ T, Z i ω) ^ (2 : ℕ)) μ := by
      convert (hprod_sq_int T).const_mul ((p.coeff T) ^ (2 : ℕ)) using 1 with ω
      ring_nf
    have habs_int :
        MeasureTheory.Integrable (fun ω =>
          |p.coeff S * ∏ i ∈ S, Z i ω| * |p.coeff T * ∏ i ∈ T, Z i ω|) μ :=
      integrable_abs_mul_of_sq_integrable μ (hscaled_meas S) (hscaled_meas T) hS_sq hT_sq
    exact MeasureTheory.Integrable.mono habs_int ((hscaled_meas S).mul (hscaled_meas T)).aestronglyMeasurable
      (by
        filter_upwards with ω
        simp [Real.norm_eq_abs, abs_mul, Finset.abs_prod, mul_left_comm, mul_comm])
  have houter_term_int :
      ∀ S : Finset (Fin n),
        MeasureTheory.Integrable (fun ω =>
          (p.coeff S * ∏ i ∈ S, Z i ω) *
            (∑ T : Finset (Fin n), p.coeff T * ∏ i ∈ T, Z i ω)) μ := by
    intro S
    have hsum :
        MeasureTheory.Integrable (fun ω =>
          ∑ T : Finset (Fin n),
            (p.coeff S * ∏ i ∈ S, Z i ω) * (p.coeff T * ∏ i ∈ T, Z i ω)) μ := by
      exact MeasureTheory.integrable_finsetSum (s := Finset.univ) (fun T _ => hterm_int S T)
    convert hsum using 1 with ω
    simp [Finset.mul_sum]
  have horth :
      ∀ S T : Finset (Fin n),
        ∫ ω, mon S ω * mon T ω ∂μ = if S = T then (1 : ℝ) else 0 := by
    intro S T
    by_cases hST : S = T
    · subst hST
      have hsq :
          (fun ω : α => mon S ω * mon S ω) = fun ω : α => (mon S ω) ^ (2 : ℕ) := by
        funext ω
        ring
      rw [hsq]
      unfold mon
      simpa using integral_monomial_sq_eq_one (μ := μ) (S := S) (Z := Z) hZ_meas hZ_indep h_var1
    · have hcross :=
        integral_monomial_cross_term_eq_zero (μ := μ) (S := S) (T := T)
          (Z := Z) hZ_meas hZ_indep h_mean0 hST
      simpa [hST] using hcross
  have h_expand :
      ∫ ω, (p.eval (fun i => Z i ω)) ^ (2 : ℕ) ∂μ
        = ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
            p.coeff S * p.coeff T * (∫ ω, mon S ω * mon T ω ∂μ) := by
    unfold MultilinearPoly.eval
    calc
      (∫ ω, (∑ S : Finset (Fin n), p.coeff S * ∏ i ∈ S, Z i ω) ^ (2 : ℕ) ∂μ)
          =
        (∫ ω,
          (∑ S : Finset (Fin n), p.coeff S * ∏ i ∈ S, Z i ω) *
            (∑ T : Finset (Fin n), p.coeff T * ∏ i ∈ T, Z i ω) ∂μ) := by
              congr 1
              funext ω
              ring
      _ =
        (∫ ω,
          ∑ S : Finset (Fin n),
            (p.coeff S * ∏ i ∈ S, Z i ω) *
              (∑ T : Finset (Fin n), p.coeff T * ∏ i ∈ T, Z i ω) ∂μ) := by
                simp [Finset.sum_mul]
      _ =
        ∑ S : Finset (Fin n),
          (∫ ω,
            (p.coeff S * ∏ i ∈ S, Z i ω) *
              (∑ T : Finset (Fin n), p.coeff T * ∏ i ∈ T, Z i ω) ∂μ) := by
                simpa using
                  (MeasureTheory.integral_finsetSum (μ := μ) (s := Finset.univ)
                    (f := fun S : Finset (Fin n) =>
                      (fun ω =>
                        (p.coeff S * ∏ i ∈ S, Z i ω) *
                          (∑ T : Finset (Fin n), p.coeff T * ∏ i ∈ T, Z i ω)))
                    (hf := by
                      intro S _
                      exact houter_term_int S))
      _ =
        ∑ S : Finset (Fin n),
          (∫ ω,
            ∑ T : Finset (Fin n),
              (p.coeff S * ∏ i ∈ S, Z i ω) *
                (p.coeff T * ∏ i ∈ T, Z i ω) ∂μ) := by
                  refine Finset.sum_congr rfl ?_
                  intro S _
                  simp [Finset.mul_sum]
      _ =
        ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
          (∫ ω,
            (p.coeff S * ∏ i ∈ S, Z i ω) *
              (p.coeff T * ∏ i ∈ T, Z i ω) ∂μ) := by
                refine Finset.sum_congr rfl ?_
                intro S _
                simpa using
                  (MeasureTheory.integral_finsetSum (μ := μ) (s := Finset.univ)
                    (f := fun T : Finset (Fin n) =>
                      (fun ω =>
                        (p.coeff S * ∏ i ∈ S, Z i ω) *
                          (p.coeff T * ∏ i ∈ T, Z i ω)))
                    (hf := by
                      intro T _
                      exact hterm_int S T))
      _ =
        ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
          p.coeff S * p.coeff T * (∫ ω, mon S ω * mon T ω ∂μ) := by
            refine Finset.sum_congr rfl ?_
            intro S _
            refine Finset.sum_congr rfl ?_
            intro T _
            have hfun :
                (fun ω : α =>
                    (p.coeff S * ∏ i ∈ S, Z i ω) * (p.coeff T * ∏ i ∈ T, Z i ω)) =
                  fun ω : α => (p.coeff S * p.coeff T) * (mon S ω * mon T ω) := by
              funext ω
              unfold mon
              ring
            rw [hfun]
            simpa [mul_assoc, mul_left_comm, mul_comm] using
              (MeasureTheory.integral_const_mul (μ := μ) (p.coeff S * p.coeff T)
                (fun ω : α => mon S ω * mon T ω))
  rw [h_expand]
  have hdiag :
      ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
          p.coeff S * p.coeff T * (if S = T then (1 : ℝ) else 0)
        = ∑ S : Finset (Fin n), (p.coeff S) ^ (2 : ℕ) := by
    refine Finset.sum_congr rfl ?_
    intro S _
    simp [pow_two]
  calc
    ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
        p.coeff S * p.coeff T * (∫ ω, mon S ω * mon T ω ∂μ)
      =
      ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
        p.coeff S * p.coeff T * (if S = T then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl ?_
          intro S _
          refine Finset.sum_congr rfl ?_
          intro T _
          rw [horth S T]
    _ = ∑ S : Finset (Fin n), (p.coeff S) ^ (2 : ℕ) := hdiag

end GenericL2

namespace CubeGaussian
open Slice

variable {n : ℕ}

/-- At `p = 1/2`, for every stage `s`, `∫ q(replaceOn X Y s)² = ∑_S (q.coeff S)²`. -/
lemma integral_eval_sq_replaceOn_half_eq_sum_coeff_sq
    (q : MultilinearPoly n) (s : Finset (Fin n)) :
    ∫ ω : Ω n,
      (q.eval (fun i =>
        LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)) ^ (2 : ℕ)
      ∂(μΩ (n := n) (1 / 2 : ℝ))
      = ∑ S : Finset (Fin n), (q.coeff S) ^ (2 : ℕ) := by
  let Z : Fin n → Ω n → ℝ := fun i ω =>
    LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω
  have hZ_meas : ∀ i : Fin n, Measurable (Z i) := by
    intro i
    by_cases hi : i ∈ s
    · simpa [Function.comp_def, Z, LindebergTelescope.replaceOn, hi, Y] using
        ((measurable_snd : Measurable fun c : Bool × ℝ => c.2).comp (measurable_pi_apply i))
    · have hstd : Measurable (stdBool (1 / 2 : ℝ)) := by
        exact measurable_of_finite (stdBool (1 / 2 : ℝ))
      simpa [Function.comp_def, Z, LindebergTelescope.replaceOn, hi, X] using
        (hstd.comp (measurable_fst.comp (measurable_pi_apply i)))
  have hZ_indep :
      ProbabilityTheory.iIndepFun Z (μΩ (n := n) (1 / 2 : ℝ)) := by
    simpa [Z] using
      (iIndepFun_replaceOn (n := n) (p0 := (1 / 2 : ℝ))
        (by norm_num) (by norm_num) (s := s))
  have h_mean0 :
      ∀ i : Fin n, ∫ ω : Ω n, Z i ω ∂(μΩ (n := n) (1 / 2 : ℝ)) = 0 := by
    intro i
    simpa [Z] using integral_replaceOn_coord_eq_zero_half (n := n) (s := s) i
  have h_var1 :
      ∀ i : Fin n, ∫ ω : Ω n, (Z i ω) ^ (2 : ℕ) ∂(μΩ (n := n) (1 / 2 : ℝ)) = 1 := by
    intro i
    simpa [Z] using integral_replaceOn_coord_sq_eq_one_half (n := n) (s := s) i
  have : MeasureTheory.IsProbabilityMeasure (μΩ (n := n) (1 / 2 : ℝ)) :=
    μ_isProbabilityMeasure (n := n) (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  simpa [Z] using
    (integral_eval_sq_eq_sum_coeff_sq_of_iIndepFun_mean0_var1
      (μ := μΩ (n := n) (1 / 2 : ℝ)) (p := q) (Z := Z)
      hZ_meas hZ_indep h_mean0 h_var1)

/-- At `p = 1/2`, for every stage `s`, the second moment of `polySplitB poly k (replaceOn X Y s)` is
`∑_S ((discreteDerivativePoly poly k).coeff S)²`. -/
lemma integral_polySplitB_sq_replaceOn_half_eq_sum_discreteDerivativePoly_coeff_sq
    (poly : MultilinearPoly n) (k : Fin n) (s : Finset (Fin n)) :
    ∫ ω : Ω n,
      (Lindeberg.polySplitB poly k (fun i =>
        LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)) ^ (2 : ℕ)
      ∂(μΩ (n := n) (1 / 2 : ℝ))
      = ∑ S : Finset (Fin n), ((discreteDerivativePoly poly k).coeff S) ^ (2 : ℕ) := by
  have hpoly :
      (fun ω : Ω n =>
        Lindeberg.polySplitB poly k (fun i =>
          LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω))
      =
      (fun ω : Ω n =>
        (discreteDerivativePoly poly k).eval (fun i =>
          LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)) := by
    funext ω
    simpa using
      (Lindeberg.polySplitB_eq_discreteDerivativePoly_eval
        (p := poly) (k := k)
        (x := fun i =>
          LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω))
  have hpoly_sq :
      (fun ω : Ω n =>
        (Lindeberg.polySplitB poly k (fun i =>
          LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)) ^ (2 : ℕ))
      =
      (fun ω : Ω n =>
        ((discreteDerivativePoly poly k).eval (fun i =>
          LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)) ^ (2 : ℕ)) := by
    funext ω
    simpa using congrArg (fun t : ℝ => t ^ (2 : ℕ)) (congrFun hpoly ω)
  have hpoly_int :
      (∫ ω : Ω n,
        (Lindeberg.polySplitB poly k (fun i =>
          LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)) ^ (2 : ℕ)
        ∂(μΩ (n := n) (1 / 2 : ℝ)))
      =
      (∫ ω : Ω n,
        ((discreteDerivativePoly poly k).eval (fun i =>
          LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)) ^ (2 : ℕ)
        ∂(μΩ (n := n) (1 / 2 : ℝ))) := by
    simpa using congrArg (fun f : Ω n → ℝ =>
      ∫ ω : Ω n, f ω ∂(μΩ (n := n) (1 / 2 : ℝ))) hpoly_sq
  calc
    ∫ ω : Ω n,
      (Lindeberg.polySplitB poly k (fun i =>
        LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)) ^ (2 : ℕ)
      ∂(μΩ (n := n) (1 / 2 : ℝ))
        =
      ∫ ω : Ω n,
        ((discreteDerivativePoly poly k).eval (fun i =>
          LindebergTelescope.replaceOn (n := n) (X n (1 / 2 : ℝ)) (Y n) s i ω)) ^ (2 : ℕ)
      ∂(μΩ (n := n) (1 / 2 : ℝ)) := hpoly_int
    _ = ∑ S : Finset (Fin n), ((discreteDerivativePoly poly k).coeff S) ^ (2 : ℕ) := by
      simpa using
        (integral_eval_sq_replaceOn_half_eq_sum_coeff_sq
          (n := n) (q := discreteDerivativePoly poly k) (s := s))

end CubeGaussian

end
end Invariance.FKMW
