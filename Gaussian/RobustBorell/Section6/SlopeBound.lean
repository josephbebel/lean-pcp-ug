import Gaussian.RobustBorell.FirstMoment.Sharp
import Gaussian.RobustBorell.Vt.MemLp
import Gaussian.RobustBorell.Epigraph.PerLevelL2FromSymmDiff
import Gaussian.RobustBorell.Slope.PoincareBridge
import Gaussian.Measure.Basic

/-!
# Bounding the slope `E[∇v_t]` by `k_t`

In Mossel–Neeman, *Robust optimality of Gaussian noise stability*, once `P_t f` is shown to be
close to `Φ(⟪a, x⟫ - b)`, Lemma 3.1 (pull-back) applies provided the slope satisfies
`|a| ≤ k_t = (e^{2t} - 1)^{-1/2}`. Here the slope is `a = E[∇v_t]` with `v_t = Φ⁻¹ ∘ P_t f`.

This file proves `‖E[∇v]‖₂ ≤ K` whenever `‖∇v(x)‖₂ ≤ K` for all `x`, and specializes it to
`v = v_t t f` with `K = k_t t`, using the pointwise gradient bound
`HalfspaceFirstMoment.sum_sq_gradient_v_t_le_k_t_sq` (Lemma 3.2 of the paper).
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

variable {n : ℕ}

noncomputable section

/-!
## `‖E[∇v]‖₂ ≤ K` from a pointwise gradient bound
-/

/-- If `∑ᵢ (∂ᵢ v(x))² ≤ K²` for every `x`, with `K > 0` and each `∂ᵢ v` measurable and in `L²(γⁿ)`,
then `‖E[∇v]‖₂ ≤ K`. -/
lemma slopeNorm_expectedGradient_le_of_forall_sum_sq_le
    (v : (Fin n → ℝ) → ℝ)
    (K : ℝ)
    (hK : 0 < K)
    (hgrad_meas : ∀ i : Fin n, Measurable (fun x => gradient' v x i))
    (hgrad_L2 : ∀ i : Fin n, MeasureTheory.MemLp (fun x => gradient' v x i) 2 (gaussianPi n))
    (h_sum_sq : ∀ x, (∑ i : Fin n, (gradient' v x i) ^ 2) ≤ K ^ 2) :
    slopeNorm (n := n) (expectedGradient (n := n) v) ≤ K := by
  classical
  have hK0 : 0 ≤ K := hK.le
  have hKne : K ≠ 0 := hK.ne'

  -- Coordinatewise, `(E[∂ᵢ v])² ≤ E[(∂ᵢ v)²]`.
  have hcoord :
      ∀ i : Fin n,
        (expectedGradient (n := n) v i) ^ 2 ≤
          ∫ x, (gradient' v x i) ^ 2 ∂(gaussianPi n) := by
    intro i
    -- Apply `sq_integral_le_integral_sq_of_abs_le_one` to `∂ᵢ v / K`.
    have hgi_meas : Measurable (fun x : Fin n → ℝ => (gradient' v x i) / K) :=
      (hgrad_meas i).div_const K
    have hgi_bdd : ∀ x : Fin n → ℝ, |(gradient' v x i) / K| ≤ 1 := by
      intro x
      have hsum := h_sum_sq x
      have hi_le : (gradient' v x i) ^ 2 ≤ K ^ 2 := by
        have : (gradient' v x i) ^ 2 ≤ ∑ j : Fin n, (gradient' v x j) ^ 2 := by
          simpa using Finset.single_le_sum (fun j _ => sq_nonneg (gradient' v x j))
            (Finset.mem_univ i)
        exact le_trans this hsum
      have habs_le : |gradient' v x i| ≤ K := by
        exact abs_le_of_sq_le_sq hi_le hK0
      have hK_abs : |K| = K := abs_of_nonneg hK0
      have : |gradient' v x i| / K ≤ 1 := by
        have h' : |gradient' v x i| ≤ (1 : ℝ) * K := by
          simpa [one_mul] using habs_le
        exact (div_le_iff₀ hK).2 h'
      simpa [abs_div, hK_abs] using this
    have : MeasureTheory.IsProbabilityMeasure (gaussianPi n) := inferInstance
    have hbase :=
      sq_integral_le_integral_sq_of_abs_le_one (μ := gaussianPi n)
        (f := fun x : Fin n → ℝ => (gradient' v x i) / K) hgi_meas hgi_bdd
    have hbase' :
        ((∫ x, gradient' v x i ∂(gaussianPi n)) / K) ^ 2 ≤
          (1 / K ^ 2) * ∫ x, (gradient' v x i) ^ 2 ∂(gaussianPi n) := by
      have hL :
          (∫ x, (gradient' v x i) / K ∂(gaussianPi n)) =
            (∫ x, gradient' v x i ∂(gaussianPi n)) / K := by
        simp [div_eq_mul_inv, MeasureTheory.integral_mul_const]
      have hR :
          (∫ x, ((gradient' v x i) / K) ^ 2 ∂(gaussianPi n)) =
            (K ^ 2)⁻¹ * ∫ x, (gradient' v x i) ^ 2 ∂(gaussianPi n) := by
        have hpt :
            (fun x : Fin n → ℝ => ((gradient' v x i) / K) ^ 2) =
              fun x : Fin n → ℝ => (gradient' v x i) ^ 2 * (K ^ 2)⁻¹ := by
          funext x
          simp [div_eq_mul_inv, pow_two, mul_assoc, mul_left_comm, mul_comm]
        calc
          (∫ x, ((gradient' v x i) / K) ^ 2 ∂(gaussianPi n))
              = ∫ x, (gradient' v x i) ^ 2 * (K ^ 2)⁻¹ ∂(gaussianPi n) := by
                  simp [hpt]
          _ = (K ^ 2)⁻¹ * ∫ x, (gradient' v x i) ^ 2 ∂(gaussianPi n) := by
                calc
                  (∫ x, (gradient' v x i) ^ 2 * (K ^ 2)⁻¹ ∂(gaussianPi n)) =
                      (∫ x, (gradient' v x i) ^ 2 ∂(gaussianPi n)) * (K ^ 2)⁻¹ := by
                        simpa using
                          (MeasureTheory.integral_mul_const (μ := gaussianPi n) (r := (K ^ 2)⁻¹)
                            (f := fun x : Fin n → ℝ => (gradient' v x i) ^ 2))
                  _ = (K ^ 2)⁻¹ * ∫ x, (gradient' v x i) ^ 2 ∂(gaussianPi n) := by
                        simp [mul_comm]
      simpa [hL, hR] using hbase

    have hmul := mul_le_mul_of_nonneg_left hbase' (sq_nonneg K)
    have hcancel : K ^ 2 * (K ^ 2)⁻¹ = 1 := by
      simp [pow_ne_zero 2 hKne]
    have hleft :
        K ^ 2 * (((∫ x, gradient' v x i ∂(gaussianPi n)) / K) ^ 2) =
          (∫ x, gradient' v x i ∂(gaussianPi n)) ^ 2 := by
      field_simp [hKne, pow_two]
    have hmul' :
        (∫ x, gradient' v x i ∂(gaussianPi n)) ^ 2 ≤
          ∫ x, (gradient' v x i) ^ 2 ∂(gaussianPi n) := by
      have hK2ne : (K ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 hKne
      have hright :
          K ^ 2 * ((K ^ 2)⁻¹ * ∫ x, (gradient' v x i) ^ 2 ∂(gaussianPi n)) =
            ∫ x, (gradient' v x i) ^ 2 ∂(gaussianPi n) := by
        calc
          K ^ 2 * ((K ^ 2)⁻¹ * ∫ x, (gradient' v x i) ^ 2 ∂(gaussianPi n)) =
              (K ^ 2 * (K ^ 2)⁻¹) * ∫ x, (gradient' v x i) ^ 2 ∂(gaussianPi n) := by
                ring_nf
          _ = ∫ x, (gradient' v x i) ^ 2 ∂(gaussianPi n) := by
                simp [hK2ne]
      have hmul'' :
          (∫ x, gradient' v x i ∂(gaussianPi n)) ^ 2 ≤
            K ^ 2 * ((K ^ 2)⁻¹ * ∫ x, (gradient' v x i) ^ 2 ∂(gaussianPi n)) := by
        simpa [hleft, mul_assoc] using hmul
      simpa [hright] using hmul''
    simpa [expectedGradient, gaussianMean] using hmul'

  -- Sum over coordinates.
  have hsum :
      ∑ i : Fin n, (expectedGradient (n := n) v i) ^ 2 ≤
        ∑ i : Fin n, ∫ x, (gradient' v x i) ^ 2 ∂(gaussianPi n) :=
    Finset.sum_le_sum (fun i _ => hcoord i)

  -- Exchange `∑` and `∫`.
  have hint :
      (∑ i : Fin n, ∫ x, (gradient' v x i) ^ 2 ∂(gaussianPi n)) =
        ∫ x, ∑ i : Fin n, (gradient' v x i) ^ 2 ∂(gaussianPi n) := by
    have h_int :
        ∀ i : Fin n, MeasureTheory.Integrable (fun x : Fin n → ℝ => (gradient' v x i) ^ 2)
          (gaussianPi n) := fun i => (hgrad_L2 i).integrable_sq
    simpa using
      (MeasureTheory.integral_finsetSum (μ := gaussianPi n)
        (s := (Finset.univ : Finset (Fin n)))
        (f := fun (i : Fin n) (x : Fin n → ℝ) => (gradient' v x i) ^ 2) (fun i _ => h_int i)).symm

  have h_int_le : ∫ x, ∑ i : Fin n, (gradient' v x i) ^ 2 ∂(gaussianPi n) ≤ K ^ 2 := by
    have h_le :
        (fun x : Fin n → ℝ => ∑ i : Fin n, (gradient' v x i) ^ 2) ≤ᵐ[gaussianPi n]
          fun _ => K ^ 2 := by
      filter_upwards with x
      exact h_sum_sq x
    have hmono :
        (∫ x, ∑ i : Fin n, (gradient' v x i) ^ 2 ∂(gaussianPi n)) ≤
          ∫ _x, K ^ 2 ∂(gaussianPi n) :=
      MeasureTheory.integral_mono_of_nonneg
        (Filter.Eventually.of_forall (fun x => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
        (MeasureTheory.integrable_const _) h_le
    have : MeasureTheory.IsProbabilityMeasure (gaussianPi n) := inferInstance
    simpa [MeasureTheory.integral_const] using hmono

  have hsum_nonneg : 0 ≤ ∑ i : Fin n, (expectedGradient (n := n) v i) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hsum_le_K2 :
      ∑ i : Fin n, (expectedGradient (n := n) v i) ^ 2 ≤ K ^ 2 := by
    have : ∑ i : Fin n, (expectedGradient (n := n) v i) ^ 2 ≤
        ∫ x, ∑ i : Fin n, (gradient' v x i) ^ 2 ∂(gaussianPi n) := by
      simpa [hint] using hsum
    exact le_trans this h_int_le
  have : Real.sqrt (∑ i : Fin n, (expectedGradient (n := n) v i) ^ 2) ≤ K := by
    exact (Real.sqrt_le_left hK0).2 (by simpa using hsum_le_K2)
  simpa [slopeNorm] using this

/-!
## The slope bound `‖E[∇v_t]‖₂ ≤ k_t`
-/

/-- For `t > 0` and a `C²` function `f` with values in `(0,1)`, polynomially growing gradient, and
`P_t f` with values in `(0,1)`, the slope of `v_t = Φ⁻¹ ∘ P_t f` satisfies
`‖E[∇v_t]‖₂ ≤ k_t`, provided each `∂ᵢ v_t` is in `L²(γⁿ)`. This is the slope condition of the
pull-back lemma (Lemma 3.1 of Mossel–Neeman). -/
lemma slopeNorm_expectedGradient_le_k_t
    (f : (Fin n → ℝ) → ℝ)
    (t : ℝ) (ht : 0 < t)
    (hf_smooth : ContDiff ℝ 2 f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_interior : ∀ x, 0 < f x ∧ f x < 1)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ j y, ‖gradient' f y j‖ ≤ C * (1 + ‖y‖ ^ m))
    (hf_meas : Measurable f)
    (hPt_interior : ∀ x, ornsteinUhlenbeck' n t f x ∈ Set.Ioo (0 : ℝ) 1)
    (hgradv_L2 : ∀ i : Fin n, MeasureTheory.MemLp (fun x => gradient' (v_t t f) x i) 2 (gaussianPi n)) :
    slopeNorm (n := n) (expectedGradient (n := n) (v_t t f)) ≤ k_t t := by
  have hkpos : 0 < k_t t := k_t_pos t ht
  have h_sum_sq : ∀ x, (∑ i : Fin n, (gradient' (v_t t f) x i) ^ 2) ≤ (k_t t) ^ 2 := by
    intro x
    have :=
      HalfspaceFirstMoment.sum_sq_gradient_v_t_le_k_t_sq (n := n) t ht f
        hf_smooth (fun y => ⟨(hf_range y).1, (hf_range y).2⟩) hf_grad_growth hPt_interior x
    simpa [sq] using this
  simpa using
    (slopeNorm_expectedGradient_le_of_forall_sum_sq_le (n := n) (v := v_t t f) (K := k_t t)
      (hK := hkpos)
      (hgrad_meas := by
        intro i
        exact measurable_gradient_v_t (n := n) (f := f) (t := t)
          (hf := hf_range) (hf_interior := hf_interior) (ht := ht)
          (hf_smooth := hf_smooth) (hf_meas := hf_meas) (hf_grad_growth := hf_grad_growth) i)
      (hgrad_L2 := hgradv_L2) (h_sum_sq := h_sum_sq))

end

end Gaussian.RobustBorell
