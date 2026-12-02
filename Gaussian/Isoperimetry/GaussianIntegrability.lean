import Gaussian.BakryLedoux.Gap.Basic
import Gaussian.Integrability.Basic
open Finset

/-!
# Polynomial moments and integrability for the Gaussian measure on `GaussianSpaceEuc`

* `integrable_norm_rpow_gaussianMeasureEuc`: `‖x‖^m` is integrable for the standard Gaussian
  measure on `GaussianSpaceEuc n`, for every `m ≥ 0`;
* `polynomial_growth_integrable_gaussianMeasureEuc`: an a.e. strongly measurable `f` with
  `|f(x)| ≤ C (1 + ‖x‖^m)` is integrable;
* `abs_carreduChampEuc_le_fderiv_mul`: Cauchy–Schwarz for the carré du champ,
  `|Γ(f,g)(x)| ≤ ‖Df(x)‖ ‖Dg(x)‖`;
* `continuous_eHessNormSq`: continuity of the squared Frobenius norm of the Hessian of a `C²`
  function.
-/

namespace Gaussian

open BigOperators Real _root_.MeasureTheory Asymptotics

variable {n r : ℕ}

open Classical


/-- The standard Gaussian measure on `GaussianSpaceEuc n` has finite moments of all orders:
`‖x‖^m` is integrable for every `m ≥ 0`.

The proof bounds `‖x‖^m ≤ n^(m/2+1) + n^(m/2) ∑ᵢ |xᵢ|^(max m 2)` and uses integrability of the
coordinate moments (`integrable_sum_coord_rpow_gaussianPi`). -/
lemma integrable_norm_rpow_gaussianMeasureEuc {n : ℕ} {m : ℝ} (hm : 0 ≤ m) :
    Integrable (fun x : GaussianSpaceEuc n => ‖x‖^m) (gaussianMeasureEuc n) := by
  by_cases hn : n = 0
  · -- n = 0 case: trivial since the space is a point
    subst hn
    -- The norm is 0, so ‖x‖^m = 0^m ≤ 1
    have : MeasureTheory.IsProbabilityMeasure (gaussianMeasureEuc 0) := by
      unfold gaussianMeasureEuc gaussianPiEuclidean
      infer_instance
    -- On a probability measure, any bounded function is integrable
    have h_bounded : ∀ x : GaussianSpaceEuc 0, ‖x‖^m ≤ 1 := fun x => by
      have h_norm_zero : ‖x‖ = 0 := by
        have : (Finset.univ : Finset (Fin 0)) = ∅ := Finset.univ_eq_empty
        simp only [EuclideanSpace.norm_eq, this, Finset.sum_empty, Real.sqrt_zero]
      rw [h_norm_zero]
      exact Real.zero_rpow_le_one m
    exact (integrable_const (1 : ℝ)).mono'
      (Measurable.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ (fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (norm_nonneg _) _)]; exact h_bounded x))
  · -- n > 0 case: use product structure and coordinate bounds
    -- gaussianMeasureEuc n = γn.map e where γn is product Gaussian
    let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    let e := MeasurableEquiv.toLp (p := 2) (Fin n → ℝ)

    have : MeasureTheory.IsProbabilityMeasure (gaussianMeasureEuc n) := by
      unfold gaussianMeasureEuc gaussianPiEuclidean
      infer_instance

    -- Use integrable_map_equiv: Integrable g (μ.map e) ↔ Integrable (g ∘ e) μ
    rw [show gaussianMeasureEuc n = γn.map e from rfl]
    rw [MeasureTheory.integrable_map_equiv e]


    -- The sum ∑_i |y_i|^p is integrable by integrable_sum_coord_rpow_gaussianPi
    have h_sum_int : Integrable (fun y : Fin n → ℝ => ∑ i, |y i|^(max m 2)) γn :=
      integrable_sum_coord_rpow_gaussianPi (le_trans (by norm_num : (0 : ℝ) ≤ 2) (le_max_right m 2))

    let bound : (Fin n → ℝ) → ℝ := fun y => (n : ℝ)^(m/2 + 1) + (n : ℝ)^(m/2) * ∑ i, |y i|^(max m 2)

    have h_bound_int : Integrable bound γn := by
      have h_const : Integrable (fun _ : Fin n → ℝ => (n : ℝ)^(m/2 + 1)) γn := integrable_const _
      exact h_const.add (h_sum_int.const_mul ((n : ℝ)^(m/2)))

    refine Integrable.mono' h_bound_int (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    -- Pointwise bound: ‖e(y)‖^m ≤ n^(m/2+1) + n^(m/2) * ∑_i |y_i|^(max m 2)
    filter_upwards with y
    simp only [Function.comp_apply]
    rw [Real.norm_of_nonneg (rpow_nonneg (norm_nonneg _) _)]
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
    -- Split based on whether ‖e(y)‖ ≤ 1 or > 1
    by_cases h_small : ‖e y‖ ≤ 1
    · -- Case ‖e(y)‖ ≤ 1: then ‖e(y)‖^m ≤ 1 ≤ n^(m/2+1) (since n ≥ 1)
      have h1 : ‖e y‖^m ≤ 1 := rpow_le_one (norm_nonneg _) h_small hm
      have h2 : (1 : ℝ) ≤ (n : ℝ)^(m/2 + 1) := one_le_rpow hn_ge1 (by linarith)
      calc ‖e y‖^m ≤ 1 := h1
        _ ≤ (n : ℝ)^(m/2 + 1) := h2
        _ ≤ (n : ℝ)^(m/2 + 1) + (n : ℝ)^(m/2) * ∑ i, |y i|^(max m 2) :=
            le_add_of_nonneg_right (mul_nonneg (rpow_nonneg (Nat.cast_nonneg n) _)
              (Finset.sum_nonneg (fun _ _ => rpow_nonneg (abs_nonneg _) _)))
    · -- Case ‖e(y)‖ > 1: use ‖e(y)‖² = ∑ |y_i|² and power inequalities
      push Not at h_small
      -- ‖e(y)‖² = ∑_i |y_i|² by definition of Euclidean norm
      have h_norm_sq : ‖e y‖^2 = ∑ i : Fin n, |y i|^2 := by
        have h := EuclideanSpace.norm_sq_eq (𝕜 := ℝ) (e y)
        simpa [e, Real.norm_eq_abs] using h
      -- Since ‖e(y)‖ > 1, we have ‖e(y)‖² > 1, so ∑ |y_i|² > 1
      have h_sum_gt1 : 1 < ∑ i : Fin n, |y i|^2 := by
        calc 1 < ‖e y‖^2 := by nlinarith [h_small]
          _ = ∑ i : Fin n, |y i|^2 := h_norm_sq
      have h_sum_ge1 : 1 ≤ ∑ i : Fin n, |y i|^2 := h_sum_gt1.le
      calc ‖e y‖^m = (‖e y‖^2)^(m/2) := by
            have h : (2 : ℝ) * (m / 2) = m := by ring
            calc
              ‖e y‖ ^ m = ‖e y‖ ^ ((2 : ℝ) * (m / 2)) := by simp only [h]
              _ = (‖e y‖ ^ (2 : ℝ)) ^ (m / 2) := by
                    simpa only [rpow_ofNat, norm_norm] using
                      (Real.rpow_mul (norm_nonneg (‖e y‖)) (2 : ℝ) (m / 2))
              _ = (‖e y‖ ^ 2) ^ (m / 2) := by
                    simp only [rpow_ofNat]
        _ = (∑ i : Fin n, |y i|^2)^(m/2) := by rw [h_norm_sq]
        _ ≤ (n : ℝ)^(m/2) * (∑ i : Fin n, |y i|^(max m 2)) := by
            by_cases hm2 : m ≤ 2
            · -- m ≤ 2: (∑ aᵢ)^(m/2) ≤ (∑ aᵢ)^1 = ∑ |y_i|² since m/2 ≤ 1 and ∑ aᵢ ≥ 1
              have hm2' : m/2 ≤ 1 := by linarith
              have hm_half_nonneg : 0 ≤ m/2 := by linarith
              simp only [max_eq_right hm2]
              -- Convert ℕ exponent to ℝ exponent using rpow_natCast
              have h_sum_eq : ∑ i : Fin n, |y i|^(2:ℝ) = ∑ i : Fin n, |y i|^(2:ℕ) := by
                apply Finset.sum_congr rfl; intro i _
                rw [← rpow_natCast]; norm_cast
              rw [← h_sum_eq]
              have h_le : (∑ i : Fin n, |y i|^(2:ℝ))^(m/2) ≤ ∑ i : Fin n, |y i|^(2:ℝ) := by
                rw [h_sum_eq]
                exact rpow_le_self_of_one_le h_sum_ge1 hm2'
              exact le_trans h_le (le_mul_of_one_le_left
                (Finset.sum_nonneg (fun i _ => rpow_nonneg (abs_nonneg (y i)) 2))
                (one_le_rpow hn_ge1 hm_half_nonneg))
            · -- m > 2: use bound ∑ aᵢ ≤ n * max aᵢ and monotonicity
              push Not at hm2
              simp only [max_eq_left hm2.le]
              -- Pick index with maximum |y_i|²
              have h_nonempty : (Finset.univ : Finset (Fin n)).Nonempty :=
                ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
              obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i => |y i|^2) h_nonempty
              have h_sum_le : ∑ i : Fin n, |y i|^2 ≤ n * |y i₀|^2 := by
                calc ∑ i : Fin n, |y i|^2 ≤ ∑ _i : Fin n, |y i₀|^2 :=
                      Finset.sum_le_sum (fun i _ => hi₀_max i (Finset.mem_univ i))
                  _ = n * |y i₀|^2 := by
                    simp only [sq_abs, Finset.sum_const, Finset.card_fin n, nsmul_eq_mul]
              calc (∑ i : Fin n, |y i|^2)^(m/2)
                  ≤ (n * |y i₀|^2)^(m/2) :=
                      rpow_le_rpow (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) h_sum_le (by linarith)
                _ = (n : ℝ)^(m/2) * (|y i₀|^2)^(m/2) := mul_rpow (Nat.cast_nonneg n) (sq_nonneg _)
                _ = (n : ℝ)^(m/2) * |y i₀|^m := by
                    congr 1
                    have h : (2 : ℝ) * (m / 2) = m := by ring
                    calc
                      (|y i₀| ^ 2) ^ (m / 2) = (|y i₀| ^ (2 : ℝ)) ^ (m / 2) := by
                        simp only [sq_abs, rpow_ofNat]
                      _ = |y i₀| ^ ((2 : ℝ) * (m / 2)) := by
                        simpa only [rpow_ofNat, sq_abs] using
                          (Real.rpow_mul (abs_nonneg (y i₀)) (2 : ℝ) (m / 2)).symm
                      _ = |y i₀| ^ m := by simp only [h]
                _ ≤ (n : ℝ)^(m/2) * ∑ i : Fin n, |y i|^m :=
                    mul_le_mul_of_nonneg_left
                      (Finset.single_le_sum (fun _ _ => rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ i₀))
                      (rpow_nonneg (Nat.cast_nonneg n) _)
        _ ≤ (n : ℝ)^(m/2 + 1) + (n : ℝ)^(m/2) * ∑ i : Fin n, |y i|^(max m 2) :=
            le_add_of_nonneg_left (rpow_nonneg (Nat.cast_nonneg n) _)

/-- Functions with polynomial growth are integrable w.r.t. Gaussian measure.

If `|f(x)| ≤ C * (1 + ‖x‖^m)` for some `C, m ≥ 0`, then `f` is integrable w.r.t. the Gaussian
measure on `GaussianSpaceEuc n`.

The proof uses `integrable_norm_rpow_gaussianMeasureEuc` which shows that Gaussian
measure has finite moments of all orders. -/
lemma polynomial_growth_integrable_gaussianMeasureEuc {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    {C m : ℝ} (hm : 0 ≤ m)
    (hf_meas : AEStronglyMeasurable f (gaussianMeasureEuc n))
    (hf : ∀ x, |f x| ≤ C * (1 + ‖x‖^m)) :
    Integrable f (gaussianMeasureEuc n) := by
  -- `gaussianMeasureEuc` is a probability measure.
  let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  let e := MeasurableEquiv.toLp (p := 2) (Fin n → ℝ)
  have hγn_prob : MeasureTheory.IsProbabilityMeasure γn := by infer_instance
  have hγ_prob : MeasureTheory.IsProbabilityMeasure (gaussianMeasureEuc n) := by
    unfold gaussianMeasureEuc gaussianPiEuclidean
    exact (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).2 hγn_prob

  -- The bound `C * (1 + ‖x‖^m)` is integrable.
  have h_const_int : Integrable (fun _ : GaussianSpaceEuc n => C) (gaussianMeasureEuc n) :=
    integrable_const C
  have h_norm_int : Integrable (fun x : GaussianSpaceEuc n => ‖x‖^m) (gaussianMeasureEuc n) :=
    integrable_norm_rpow_gaussianMeasureEuc hm
  have h_bound_int : Integrable (fun x => C * (1 + ‖x‖^m)) (gaussianMeasureEuc n) := by
    have h1 : Integrable (fun x => C * 1) (gaussianMeasureEuc n) := integrable_const _
    have h2 : Integrable (fun x => C * ‖x‖^m) (gaussianMeasureEuc n) := h_norm_int.const_mul C
    exact (h1.add h2).congr (by
      filter_upwards with x
      simp only [Pi.add_apply, mul_one]
      ring)

  -- Domination by the integrable bound
  refine Integrable.mono' h_bound_int hf_meas ?_
  -- |f x| ≤ C * (1 + ‖x‖^m) a.e.
  filter_upwards with x
  rw [Real.norm_eq_abs]
  exact hf x

/-- Cauchy–Schwarz for the carré du champ in terms of `fderiv` norms:
`|Γ(f,g)(x)| ≤ ‖Df(x)‖ · ‖Dg(x)‖`.

This is convenient when polynomial growth hypotheses are stated using `iteratedFDeriv` norms. -/
lemma abs_carreduChampEuc_le_fderiv_mul {n : ℕ} (f g : GaussianSpaceEuc n → ℝ)
    (x : GaussianSpaceEuc n) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    |carreduChampEuc f g x| ≤ ‖fderiv ℝ f x‖ * ‖fderiv ℝ g x‖ := by
  have hCS := carreduChampEuc_abs_le (n := n) f g x
  have hf_sqrt : Real.sqrt (∑ i : Fin n, (eGrad f x i)^2) ≤ ‖fderiv ℝ f x‖ :=
    sqrt_sum_eGrad_sq_le_fderiv_norm f x hf
  have hg_sqrt : Real.sqrt (∑ i : Fin n, (eGrad g x i)^2) ≤ ‖fderiv ℝ g x‖ :=
    sqrt_sum_eGrad_sq_le_fderiv_norm g x hg
  exact le_trans hCS (mul_le_mul hf_sqrt hg_sqrt (Real.sqrt_nonneg _) (by positivity))

/-- Continuity of the squared Frobenius norm of the Euclidean Hessian. -/
lemma continuous_eHessNormSq {n : ℕ} (f : GaussianSpaceEuc n → ℝ) (hf : ContDiff ℝ 2 f) :
    Continuous (fun x => eHessNormSq f x) := by
  classical
  unfold eHessNormSq
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  have hcont : Continuous fun x => eHess f x i j := by
    have : ContDiff ℝ (0 : ℕ∞) (fun x => eHess f x i j) := by
      simpa only [WithTop.coe_zero, contDiff_zero] using
        (eHess_contDiff (n := n) (m := (0 : ℕ∞)) f (by simpa using hf) i j)
    simpa only using this.continuous
  exact (hcont.mul hcont).congr (by
    intro x
    simp [sq])

end Gaussian
