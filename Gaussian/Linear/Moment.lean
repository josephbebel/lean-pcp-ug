import Gaussian.Isoperimetry.Euclidean.LinearFunctional
import Gaussian.Measure.HigherMoments
import Gaussian.Integrability.Basic
import Gaussian.Measure.Mean
import Gaussian.Measure.Moments

/-!
# Third absolute moment of Gaussian linear forms

The third absolute moment of a standard Gaussian is at most `2`, and hence
`E |∑ aᵢ zᵢ|³ ≤ 2 (∑ aᵢ²)^(3/2)` under the standard Gaussian measure
(`gaussianMean_abs_linearFunctional_pow_three_le_two_mul`).
-/

namespace Gaussian

open scoped BigOperators
open _root_.MeasureTheory ProbabilityTheory Gaussian

noncomputable section

lemma abs_cube_le_half_sq_add_fourth (x : ℝ) :
    |x| ^ (3 : ℕ) ≤ ((x ^ (2 : ℕ)) + (x ^ (4 : ℕ))) / 2 := by
  have hsq : 0 ≤ (|x| - |x| ^ (2 : ℕ)) ^ (2 : ℕ) := by positivity
  have habs2 : |x| ^ (2 : ℕ) = x ^ (2 : ℕ) := by
    rw [sq_abs]
  have habs4 : |x| ^ (4 : ℕ) = x ^ (4 : ℕ) := by
    calc
      |x| ^ (4 : ℕ) = (|x| ^ (2 : ℕ)) ^ (2 : ℕ) := by ring_nf
      _ = (x ^ (2 : ℕ)) ^ (2 : ℕ) := by rw [habs2]
      _ = x ^ (4 : ℕ) := by ring_nf
  nlinarith [hsq, abs_nonneg x]

lemma integral_abs_pow_three_gaussianReal_zero_one_le_two :
    (∫ x, |x| ^ (3 : ℕ) ∂(gaussianReal (0 : ℝ) (1 : NNReal))) ≤ 2 := by
  have h_int3 :
      Integrable (fun x : ℝ => |x| ^ (3 : ℕ)) (gaussianReal (0 : ℝ) (1 : NNReal)) := by
    convert integrable_abs_rpow_gaussianReal (m := (3 : ℝ)) (by positivity) using 1
    funext x
    simp
  have h_int2 :
      Integrable (fun x : ℝ => x ^ (2 : ℕ)) (gaussianReal (0 : ℝ) (1 : NNReal)) := by
    convert integrable_abs_rpow_gaussianReal (m := (2 : ℝ)) (by positivity) using 1
    funext x
    simp [sq_abs]
  have h_int4 :
      Integrable (fun x : ℝ => x ^ (4 : ℕ)) (gaussianReal (0 : ℝ) (1 : NNReal)) := by
    convert integrable_abs_rpow_gaussianReal (m := (4 : ℝ)) (by positivity) using 1
    funext x
    have hsq : |x| ^ (2 : ℕ) = x ^ (2 : ℕ) := by
      rw [sq_abs]
    have hpow_nat : |x| ^ (4 : ℕ) = x ^ (4 : ℕ) := by
      calc
        |x| ^ (4 : ℕ) = (|x| ^ (2 : ℕ)) ^ (2 : ℕ) := by ring_nf
        _ = (x ^ (2 : ℕ)) ^ (2 : ℕ) := by rw [hsq]
        _ = x ^ (4 : ℕ) := by ring_nf
    simpa [Real.rpow_natCast] using hpow_nat.symm
  have h_int24 :
      Integrable (fun x : ℝ => ((x ^ (2 : ℕ)) + (x ^ (4 : ℕ))) / 2)
        (gaussianReal (0 : ℝ) (1 : NNReal)) := by
    convert (h_int2.add h_int4).const_mul ((2 : ℝ)⁻¹) using 1
    funext x
    simp
    ring
  calc
    (∫ x, |x| ^ (3 : ℕ) ∂(gaussianReal (0 : ℝ) (1 : NNReal)))
        ≤
      ∫ x, ((x ^ (2 : ℕ)) + (x ^ (4 : ℕ))) / 2 ∂(gaussianReal (0 : ℝ) (1 : NNReal)) := by
          apply integral_mono h_int3
          · exact h_int24
          · intro x
            exact abs_cube_le_half_sq_add_fourth x
    _ =
      ((∫ x, x ^ (2 : ℕ) ∂(gaussianReal (0 : ℝ) (1 : NNReal))) +
        (∫ x, x ^ (4 : ℕ) ∂(gaussianReal (0 : ℝ) (1 : NNReal)))) / 2 := by
          rw [integral_div]
          rw [integral_add h_int2 h_int4]
    _ = 2 := by
          have h2 :
              (∫ x, x ^ (2 : ℕ) ∂(gaussianReal (0 : ℝ) (1 : NNReal))) = 1 := by
            simpa using (gaussian_moments).2
          have h4 :
              (∫ x, x ^ (4 : ℕ) ∂(gaussianReal (0 : ℝ) (1 : NNReal))) = 3 := by
            simpa using ProbabilityTheory.integral_pow_four_gaussianReal_zero_one
          rw [h2, h4]
          norm_num

lemma linearFunctional_eq_zero_of_sq_sum_eq_zero
    {n : ℕ} (a : Fin n → ℝ) (hsq : ∑ i, (a i) ^ (2 : ℕ) = 0) :
    Gaussian.linearFunctional a = 0 := by
  ext z
  have ha0 : ∀ i : Fin n, a i = 0 := by
    intro i
    have hsum_nonneg : ∀ j : Fin n, 0 ≤ (a j) ^ (2 : ℕ) := by
      intro j
      positivity
    have hi :
        (a i) ^ (2 : ℕ) ≤ ∑ j : Fin n, (a j) ^ (2 : ℕ) :=
      Finset.single_le_sum
        (fun j _ => hsum_nonneg j)
        (by simp : i ∈ (Finset.univ : Finset (Fin n)))
    rw [hsq] at hi
    nlinarith
  simp [Gaussian.linearFunctional, ha0]

/-- The third absolute moment of a Gaussian linear form:
`E |∑ aᵢ zᵢ|³ ≤ 2 (∑ aᵢ²)^(3/2)` under the standard Gaussian measure on `ℝⁿ`. -/
lemma gaussianMean_abs_linearFunctional_pow_three_le_two_mul
    {n : ℕ} (a : Fin n → ℝ) :
    _root_.gaussianMean n (fun z => |Gaussian.linearFunctional a z| ^ (3 : ℕ))
      ≤
    2 * (∑ i : Fin n, (a i) ^ (2 : ℕ)) ^ (3 / 2 : ℝ) := by
  let s : ℝ := ∑ i : Fin n, (a i) ^ (2 : ℕ)
  have hs0 : 0 ≤ s := by
    exact Finset.sum_nonneg fun i _ => by positivity
  by_cases hs : s = 0
  · have hzero : Gaussian.linearFunctional a = 0 :=
      linearFunctional_eq_zero_of_sq_sum_eq_zero a hs
    have hrhs : 0 ≤ 2 * (∑ i : Fin n, (a i) ^ (2 : ℕ)) ^ (3 / 2 : ℝ) := by
      positivity
    have hleft : _root_.gaussianMean n (fun z => |Gaussian.linearFunctional a z| ^ (3 : ℕ)) = 0 := by
      unfold _root_.gaussianMean
      simp [hzero]
    rw [hleft]
    exact hrhs
  · let σ : ℝ := Real.sqrt s
    have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
    have hσpos : 0 < σ := Real.sqrt_pos.2 (lt_of_le_of_ne hs0 (Ne.symm hs))
    let v : Fin n → ℝ := fun i => a i / σ
    have hv : ∑ i : Fin n, (v i) ^ (2 : ℕ) = 1 := by
      have hσ2 : σ ^ (2 : ℕ) = s := by
        dsimp [σ]
        simpa [pow_two] using Real.sq_sqrt hs0
      calc
        ∑ i : Fin n, (v i) ^ (2 : ℕ) = s / σ ^ (2 : ℕ) := by
                rw [Finset.sum_div]
                congr 1
                ext i
                dsimp [v]
                field_simp [hσpos.ne']
        _ = 1 := by
              rw [hσ2]
              field_simp [hs]
    have hscale :
        ∀ z : Fin n → ℝ,
          Gaussian.linearFunctional a z = σ * Gaussian.linearFunctional v z := by
      intro z
      unfold Gaussian.linearFunctional v
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hσne : σ ≠ 0 := hσpos.ne'
      calc
        a i * z i = (σ * (a i / σ)) * z i := by
          field_simp [hσne]
        _ = σ * ((a i / σ) * z i) := by ring
    have hmap :
        _root_.gaussianMean n (fun z => |Gaussian.linearFunctional v z| ^ (3 : ℕ))
          =
        ∫ u : ℝ, |u| ^ (3 : ℕ) ∂(gaussianReal (0 : ℝ) (1 : NNReal)) := by
      have h_push :
          Measure.map (Gaussian.linearFunctional v)
            (Measure.pi (fun _ : Fin n => gaussianReal (0 : ℝ) (1 : NNReal))) =
            gaussianReal (0 : ℝ) (1 : NNReal) := by
        simpa using (Gaussian.gaussianPi_map_linearFunctional (n := n) v hv)
      have h_meas : Measurable (Gaussian.linearFunctional v) := Gaussian.linearFunctional_measurable v
      unfold _root_.gaussianMean
      calc
        ∫ z : Fin n → ℝ, |Gaussian.linearFunctional v z| ^ (3 : ℕ)
            ∂Measure.pi (fun _ : Fin n => gaussianReal (0 : ℝ) (1 : NNReal))
            =
          ∫ u : ℝ, |u| ^ (3 : ℕ)
            ∂Measure.map (Gaussian.linearFunctional v)
              (Measure.pi (fun _ : Fin n => gaussianReal (0 : ℝ) (1 : NNReal))) := by
                simpa using
                  (MeasureTheory.integral_map h_meas.aemeasurable
                    ((by fun_prop : Measurable fun u : ℝ => |u| ^ (3 : ℕ)).aestronglyMeasurable)
                    (μ := Measure.pi (fun _ : Fin n => gaussianReal (0 : ℝ) (1 : NNReal)))
                    (f := fun u : ℝ => |u| ^ (3 : ℕ))).symm
        _ = ∫ u : ℝ, |u| ^ (3 : ℕ) ∂(gaussianReal (0 : ℝ) (1 : NNReal)) := by
              simp [h_push]
    calc
      _root_.gaussianMean n (fun z => |Gaussian.linearFunctional a z| ^ (3 : ℕ))
          =
        σ ^ (3 : ℕ) * _root_.gaussianMean n (fun z => |Gaussian.linearFunctional v z| ^ (3 : ℕ)) := by
            unfold _root_.gaussianMean
            dsimp
            rw [← MeasureTheory.integral_const_mul]
            refine integral_congr_ae ?_
            filter_upwards with z
            rw [hscale z, abs_mul]
            rw [abs_of_nonneg hσ0]
            ring
      _ ≤ σ ^ (3 : ℕ) * 2 := by
            gcongr
            rw [hmap]
            exact integral_abs_pow_three_gaussianReal_zero_one_le_two
      _ = 2 * s ^ (3 / 2 : ℝ) := by
            rw [mul_comm]
            unfold σ
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hs0]
            norm_num

end

end Gaussian
