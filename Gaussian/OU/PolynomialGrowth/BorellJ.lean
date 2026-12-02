import Gaussian.Borell.J.FDeriv
import Gaussian.Borell.J.ContinuousOn
import Gaussian.Bivariate.Marginal
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Probability.Distributions.Gaussian.Real
import Gaussian.Borell.RtPath.FormulaHelpers

/-!
# Polynomial moments under the bivariate Gaussian

The bivariate Gaussian density in terms of its quadratic form, and integrability of polynomial
moments under the product `∏ᵢ bivariateGaussian ρ`.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical

/-- The bivariate Gaussian density in terms of the quadratic form `Q = quadraticFormQ`:
`φ_ρ(v, w) = (2π√(1-ρ²))⁻¹ · exp(-Q(v, w, ρ))`. -/
lemma bivariateGaussian_density_eq (v w ρ : ℝ) (_hρ : |ρ| < 1) :
    bivariateGaussianPDF ρ v w =
      (2 * Real.pi * Real.sqrt (1 - ρ^2))⁻¹ * Real.exp (-quadraticFormQ v w ρ) := by
  unfold bivariateGaussianPDF quadraticFormQ
  -- Exponent: -(v² - 2ρvw + w²)/(2(1-ρ²)) = -((v² + w² - 2ρvw)/(2(1-ρ²)))
  ring_nf

/-- For `0 < ρ < 1` and `m ≥ 0`, the function `C * (1 + (∑ᵢ (|xᵢ| + |yᵢ|))^m)` is integrable
against the product measure `μn = ∏ᵢ bivariateGaussian ρ` on `Fin n → ℝ × ℝ`.

Both marginals of `bivariateGaussian ρ` are standard Gaussian, which has finite moments of
every order; the power of the sum is bounded by `n^m 2^m ∑ᵢ (|xᵢ|^m + |yᵢ|^m)`. -/
lemma integrable_polynomial_bivariateGaussian {n : ℕ} (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (C m : ℝ) (hm_nonneg : 0 ≤ m) :
    let μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
    MeasureTheory.Integrable (fun xy : Fin n → ℝ × ℝ =>
      C * (1 + (∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖))^m)) μn := by
  classical
  intro μn
  by_cases hzero : n = 0
  · subst hzero
    simp [μn]
  -- Base integrability on Gaussian marginals.
  have h_int_gauss : Integrable (fun x : ℝ => ‖x‖ ^ m) (ProbabilityTheory.gaussianReal 0 1) := by
    have h_memLp :=
      ProbabilityTheory.memLp_id_gaussianReal' (μ := 0) (v := 1) (p := ENNReal.ofReal m) (by simp)
    simpa [ENNReal.toReal_ofReal hm_nonneg] using h_memLp.integrable_norm_rpow'
  have h_int_fst : Integrable (fun p : ℝ × ℝ => ‖p.1‖ ^ m) (bivariateGaussian ρ) := by
    have h_map_fst : Measure.map Prod.fst (bivariateGaussian ρ) =
        ProbabilityTheory.gaussianReal 0 1 := by
      simpa [MeasureTheory.Measure.fst] using (bivariateGaussian_fst_marginal (ρ := ρ))
    have h_map :
        Integrable (fun x : ℝ => ‖x‖ ^ m) (Measure.map Prod.fst (bivariateGaussian ρ)) := by
      simpa [h_map_fst] using h_int_gauss
    change Integrable ((fun x : ℝ => ‖x‖ ^ m) ∘ Prod.fst) (bivariateGaussian ρ)
    exact
      Integrable.comp_measurable (μ := bivariateGaussian ρ) (f := Prod.fst)
        (g := fun x : ℝ => ‖x‖ ^ m) h_map measurable_fst
  have h_int_snd : Integrable (fun p : ℝ × ℝ => ‖p.2‖ ^ m) (bivariateGaussian ρ) := by
    have h_map_snd : Measure.map Prod.snd (bivariateGaussian ρ) =
        ProbabilityTheory.gaussianReal 0 1 := by
      simpa [MeasureTheory.Measure.snd] using
        (bivariateGaussian_snd_marginal ρ (by
          rw [abs_of_pos hρ.1]
          exact hρ.2.le))
    have h_map :
        Integrable (fun x : ℝ => ‖x‖ ^ m) (Measure.map Prod.snd (bivariateGaussian ρ)) := by
      simpa [h_map_snd] using h_int_gauss
    change Integrable ((fun x : ℝ => ‖x‖ ^ m) ∘ Prod.snd) (bivariateGaussian ρ)
    exact
      Integrable.comp_measurable (μ := bivariateGaussian ρ) (f := Prod.snd)
        (g := fun x : ℝ => ‖x‖ ^ m) h_map measurable_snd

  -- Lift coordinatewise integrability to μn.
  have h_int_fst_i : ∀ i : Fin n,
      Integrable (fun xy : Fin n → ℝ × ℝ => ‖(xy i).1‖ ^ m) μn := by
    intro i
    simpa [μn] using
      (MeasureTheory.integrable_comp_eval (μ := fun _ : Fin n => bivariateGaussian ρ)
        (i := i) (f := fun p : ℝ × ℝ => ‖p.1‖ ^ m) h_int_fst)
  have h_int_snd_i : ∀ i : Fin n,
      Integrable (fun xy : Fin n → ℝ × ℝ => ‖(xy i).2‖ ^ m) μn := by
    intro i
    simpa [μn] using
      (MeasureTheory.integrable_comp_eval (μ := fun _ : Fin n => bivariateGaussian ρ)
        (i := i) (f := fun p : ℝ × ℝ => ‖p.2‖ ^ m) h_int_snd)

  have h_int_sum_i : ∀ i : Fin n,
      Integrable (fun xy : Fin n → ℝ × ℝ =>
        (‖(xy i).1‖ + ‖(xy i).2‖) ^ m) μn := by
    intro i
    have h_int_pair :
        Integrable (fun xy : Fin n → ℝ × ℝ =>
          ‖(xy i).1‖ ^ m + ‖(xy i).2‖ ^ m) μn :=
      (h_int_fst_i i).add (h_int_snd_i i)
    have h_int_bound :
        Integrable (fun xy : Fin n → ℝ × ℝ =>
          (2 : ℝ) ^ m * (‖(xy i).1‖ ^ m + ‖(xy i).2‖ ^ m)) μn :=
      h_int_pair.const_mul ((2 : ℝ) ^ m)
    have h_bound :
        ∀ xy : Fin n → ℝ × ℝ,
          ‖(‖(xy i).1‖ + ‖(xy i).2‖) ^ m‖ ≤
            (2 : ℝ) ^ m * (‖(xy i).1‖ ^ m + ‖(xy i).2‖ ^ m) := by
      intro xy
      set a : ℝ := ‖(xy i).1‖
      set b : ℝ := ‖(xy i).2‖
      have ha : 0 ≤ a := by
        dsimp [a]
        exact abs_nonneg _
      have hb : 0 ≤ b := by
        dsimp [b]
        exact abs_nonneg _
      have hsum_le : a + b ≤ 2 * max a b := by
        have ha' : a ≤ max a b := le_max_left _ _
        have hb' : b ≤ max a b := le_max_right _ _
        linarith
      have hpow :
          (a + b) ^ m ≤ (2 * max a b) ^ m :=
        rpow_le_rpow (by nlinarith [ha, hb]) hsum_le hm_nonneg
      have hmul :
          (2 * max a b) ^ m = (2 : ℝ) ^ m * (max a b) ^ m := by
        have hmax_nonneg : 0 ≤ max a b := by
          exact le_max_of_le_left ha
        simpa [mul_comm] using (mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hmax_nonneg)
      have hmax_pow_le :
          (max a b) ^ m ≤ a ^ m + b ^ m := by
        by_cases h : a ≤ b
        · have hbpow : b ^ m ≤ a ^ m + b ^ m := by
            exact by nlinarith [Real.rpow_nonneg hb m, Real.rpow_nonneg ha m]
          simpa [max_eq_right h] using hbpow
        · have h' : b ≤ a := le_of_not_ge h
          have hapow : a ^ m ≤ a ^ m + b ^ m := by
            exact by nlinarith [Real.rpow_nonneg ha m, Real.rpow_nonneg hb m]
          simpa [max_eq_left h'] using hapow
      have h2m_nonneg : 0 ≤ (2 : ℝ) ^ m := by
        exact Real.rpow_nonneg (by norm_num : 0 ≤ (2 : ℝ)) m
      have hsum_nonneg : 0 ≤ (‖(xy i).1‖ + ‖(xy i).2‖) ^ m := by
        exact Real.rpow_nonneg (add_nonneg ha hb) m
      calc
        ‖(‖(xy i).1‖ + ‖(xy i).2‖) ^ m‖
            = |(a + b) ^ m| := by
                simp [a, b, Real.norm_eq_abs]
        _ = (a + b) ^ m := by
                exact abs_of_nonneg hsum_nonneg
        _ ≤ (2 * max a b) ^ m := hpow
        _ = (2 : ℝ) ^ m * (max a b) ^ m := hmul
        _ ≤ (2 : ℝ) ^ m * (a ^ m + b ^ m) := by
              exact mul_le_mul_of_nonneg_left hmax_pow_le h2m_nonneg
    have h_meas :
        AEStronglyMeasurable (fun xy : Fin n → ℝ × ℝ =>
          (‖(xy i).1‖ + ‖(xy i).2‖) ^ m) μn := by
      have h_meas' :
          Measurable (fun xy : Fin n → ℝ × ℝ =>
            (‖(xy i).1‖ + ‖(xy i).2‖) ^ m) := by
        fun_prop
      exact h_meas'.aestronglyMeasurable
    exact Integrable.mono' h_int_bound h_meas (ae_of_all _ h_bound)

  -- Sum of coordinate powers is integrable.
  have h_int_sum_pow :
      Integrable (fun xy : Fin n → ℝ × ℝ =>
        ∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖) ^ m) μn := by
    simpa using
      (MeasureTheory.integrable_finsetSum (s := Finset.univ) (fun i _hi => h_int_sum_i i))

  -- (∑ᵢ aᵢ)^m is controlled by a constant times ∑ᵢ aᵢ^m.
  have h_bound_sum :
      ∀ xy : Fin n → ℝ × ℝ,
        ‖(∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖)) ^ m‖ ≤
          (n : ℝ) ^ m *
            (∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖) ^ m) := by
    intro xy
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hzero
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
      refine ⟨⟨0, hn_pos⟩, by simp⟩
    obtain ⟨i0, _hi0, hmax⟩ :=
      Finset.exists_max_image (s := (Finset.univ : Finset (Fin n)))
        (f := fun i => ‖(xy i).1‖ + ‖(xy i).2‖) hne
    have hsum_le :
        (∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖)) ≤
          (n : ℝ) * (‖(xy i0).1‖ + ‖(xy i0).2‖) := by
      have hsum :
          (∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖)) ≤
            (Finset.univ.card : ℕ) • (‖(xy i0).1‖ + ‖(xy i0).2‖) :=
        Finset.sum_le_card_nsmul (s := (Finset.univ : Finset (Fin n)))
          (f := fun i => ‖(xy i).1‖ + ‖(xy i).2‖)
          (n := ‖(xy i0).1‖ + ‖(xy i0).2‖)
          (by
            intro i hi
            simpa using hmax i hi)
      have hsum' :
          (∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖)) ≤
            (n : ℝ) * ‖(xy i0).1‖ + (n : ℝ) * ‖(xy i0).2‖ := by
        simpa [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add] using hsum
      calc
        (∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖))
            ≤ (n : ℝ) * ‖(xy i0).1‖ + (n : ℝ) * ‖(xy i0).2‖ := hsum'
        _ = (n : ℝ) * (‖(xy i0).1‖ + ‖(xy i0).2‖) := by ring
    have hterm_nonneg : ∀ i : Fin n, 0 ≤ ‖(xy i).1‖ + ‖(xy i).2‖ := by
      intro i
      exact add_nonneg (norm_nonneg ((xy i).1)) (norm_nonneg ((xy i).2))
    have hpow :
        (∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖)) ^ m ≤
          ((n : ℝ) * (‖(xy i0).1‖ + ‖(xy i0).2‖)) ^ m :=
      rpow_le_rpow (by
        exact Finset.sum_nonneg (by intro i _; exact hterm_nonneg i)) hsum_le hm_nonneg
    have hmul :
        ((n : ℝ) * (‖(xy i0).1‖ + ‖(xy i0).2‖)) ^ m =
          (n : ℝ) ^ m * (‖(xy i0).1‖ + ‖(xy i0).2‖) ^ m := by
      have h_nonneg : 0 ≤ (‖(xy i0).1‖ + ‖(xy i0).2‖) := by
        exact add_nonneg (norm_nonneg ((xy i0).1)) (norm_nonneg ((xy i0).2))
      simpa using (mul_rpow (by positivity : 0 ≤ (n : ℝ)) h_nonneg)
    have hterm_le :
        (‖(xy i0).1‖ + ‖(xy i0).2‖) ^ m ≤
          ∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖) ^ m := by
      refine Finset.single_le_sum (s := (Finset.univ : Finset (Fin n)))
        (f := fun i => (‖(xy i).1‖ + ‖(xy i).2‖) ^ m) (a := i0) ?_ ?_
      · intro i _hi
        exact Real.rpow_nonneg (add_nonneg (norm_nonneg ((xy i).1)) (norm_nonneg ((xy i).2))) m
      · simp
    have hn_nonneg : 0 ≤ (n : ℝ) ^ m := by
      exact Real.rpow_nonneg (by positivity : 0 ≤ (n : ℝ)) m
    have hsum_nonneg :
        0 ≤ (∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖)) ^ m := by
      exact Real.rpow_nonneg
        (by exact Finset.sum_nonneg (by intro i _; exact hterm_nonneg i)) m
    calc
      ‖(∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖)) ^ m‖
          = |(∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖)) ^ m| := by
              simp [Real.norm_eq_abs]
      _ = (∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖)) ^ m := by
              exact abs_of_nonneg hsum_nonneg
      _ ≤ ((n : ℝ) * (‖(xy i0).1‖ + ‖(xy i0).2‖)) ^ m := hpow
      _ = (n : ℝ) ^ m * (‖(xy i0).1‖ + ‖(xy i0).2‖) ^ m := hmul
      _ ≤ (n : ℝ) ^ m *
          (∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖) ^ m) := by
            exact mul_le_mul_of_nonneg_left hterm_le hn_nonneg

  have h_int_pow :
      Integrable (fun xy : Fin n → ℝ × ℝ =>
        (∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖)) ^ m) μn := by
    have h_int_bound :
        Integrable (fun xy : Fin n → ℝ × ℝ =>
          (n : ℝ) ^ m * ∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖) ^ m) μn :=
      h_int_sum_pow.const_mul ((n : ℝ) ^ m)
    have h_meas :
        AEStronglyMeasurable (fun xy : Fin n → ℝ × ℝ =>
          (∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖)) ^ m) μn := by
      have h_meas' :
          Measurable (fun xy : Fin n → ℝ × ℝ =>
            (∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖)) ^ m) := by
        fun_prop
      exact h_meas'.aestronglyMeasurable
    exact Integrable.mono' h_int_bound h_meas (ae_of_all _ h_bound_sum)

  have h_int_total :
      Integrable (fun xy : Fin n → ℝ × ℝ =>
        1 + (∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖)) ^ m) μn :=
    (integrable_const (1 : ℝ)).add h_int_pow
  exact h_int_total.const_mul C

end Gaussian
