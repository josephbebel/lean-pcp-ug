import Gaussian.Borell.BivariateIBP.Conditional
import Gaussian.Bivariate.Marginal
import Gaussian.Bivariate.Coupling.SwapInvariant
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Coordinate-swap symmetry of the correlated Gaussian pair

The product bivariate Gaussian measure is invariant under swapping `(xⱼ, yⱼ) ↦ (yⱼ, xⱼ)`
(`bivariateGaussian_pi_map_coordSwap`). This gives the `y`-coordinate integration by parts
`E[yᵢ F(X, Y)] = E[ρ ∂F/∂xᵢ + ∂F/∂yᵢ]` (`gaussianIBP_conditional_bivariate_y`) from the
`x`-coordinate version `gaussianIBP_conditional_bivariate`. The file also proves integrability of
polynomials in `∑ⱼ (|xⱼ| + |yⱼ|)` (`integrable_polynomial_bivariateGaussian'`), elementary
polynomial domination bounds, and measurability of partial gradients of `C¹` functions of
`(x, y)`.
-/

open Finset
namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical

/-- The coordinate swap `((x₁, y₁), …, (xₙ, yₙ)) ↦ ((y₁, x₁), …, (yₙ, xₙ))` on `(ℝ × ℝ)ⁿ`. -/
def coordSwap {n : ℕ} : (Fin n → ℝ × ℝ) → (Fin n → ℝ × ℝ) :=
  fun xy j => (xy j).swap

/-- `coordSwap` is measurable. -/
lemma measurable_coordSwap {n : ℕ} : Measurable (@coordSwap n) := by
  apply Measurable.of_eval (fun j => ?_)
  exact measurable_swap.comp (measurable_pi_apply j)

/-- `coordSwap` is an involution. -/
lemma coordSwap_coordSwap {n : ℕ} (xy : Fin n → ℝ × ℝ) : coordSwap (coordSwap xy) = xy := by
  funext j
  simp only [coordSwap, Prod.swap_swap]

/-- The bivariate Gaussian with correlation `ρ` (`ρ² ≤ 1`) is invariant under `Prod.swap`. -/
lemma _root_.Gaussian.Borell.bivariateGaussian_map_swap (ρ : ℝ) (hρ : ρ^2 ≤ 1) :
    (bivariateGaussian ρ).map Prod.swap = bivariateGaussian ρ := by
  unfold bivariateGaussian
  let μ := ProbabilityTheory.gaussianReal 0 1
  have h_meas : Measurable (gaussianCoupling ρ) := (gaussianCoupling ρ).measurable
  rw [Measure.map_map measurable_swap h_meas]
  exact gaussianCoupling_swap_invariant ρ hρ

/-- The second marginal of the bivariate Gaussian with correlation `ρ` (`ρ² ≤ 1`) is the standard
Gaussian. It follows from `bivariateGaussian_fst_marginal` and swap invariance. -/
lemma bivariateGaussian_snd' (ρ : ℝ) (hρ : ρ^2 ≤ 1) :
    (bivariateGaussian ρ).snd = ProbabilityTheory.gaussianReal 0 1 := by
  have h_swap := Gaussian.Borell.bivariateGaussian_map_swap ρ hρ
  have h_fst := bivariateGaussian_fst_marginal ρ
  -- `snd μ = fst (μ.map swap) = fst μ`
  calc (bivariateGaussian ρ).snd
      = (bivariateGaussian ρ).map Prod.snd := rfl
    _ = ((bivariateGaussian ρ).map Prod.swap).map Prod.snd := by rw [h_swap]
    _ = (bivariateGaussian ρ).map (Prod.snd ∘ Prod.swap) := by
        rw [Measure.map_map measurable_snd measurable_swap]
    _ = (bivariateGaussian ρ).map Prod.fst := rfl
    _ = (bivariateGaussian ρ).fst := rfl
    _ = ProbabilityTheory.gaussianReal 0 1 := h_fst

/-- For `|ρ| < 1`, `m ≥ 0` and any `C`, the function `C (1 + (∑ᵢ (|xᵢ| + |yᵢ|))^m)` is
integrable against the `n`-fold product of `bivariateGaussian ρ`. -/
lemma integrable_polynomial_bivariateGaussian' {n : ℕ} (ρ : ℝ) (hρ : |ρ| < 1)
    (C m : ℝ) (hm_nonneg : 0 ≤ m) :
    let μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
    MeasureTheory.Integrable (fun xy : Fin n → ℝ × ℝ =>
      C * (1 + (∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖))^m)) μn := by
  classical
  intro μn
  by_cases hzero : n = 0
  · subst hzero
    simp [μn]
  have hρ_sq : ρ^2 ≤ 1 := le_of_lt ((sq_lt_one_iff_abs_lt_one ρ).mpr hρ)
  -- integrability against the Gaussian marginals
  have h_int_gauss : Integrable (fun x : ℝ => ‖x‖ ^ m) (ProbabilityTheory.gaussianReal 0 1) := by
    have h_memLp :=
      ProbabilityTheory.memLp_id_gaussianReal' (μ := 0) (v := 1) (p := ENNReal.ofReal m) (by simp)
    simpa [ENNReal.toReal_ofReal hm_nonneg] using h_memLp.integrable_norm_rpow'
  have h_int_fst : Integrable (fun p : ℝ × ℝ => ‖p.1‖ ^ m) (bivariateGaussian ρ) := by
    have h_map_fst : Measure.map Prod.fst (bivariateGaussian ρ) =
        ProbabilityTheory.gaussianReal 0 1 := by
      simpa [MeasureTheory.Measure.fst] using (bivariateGaussian_fst_marginal ρ)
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
      simpa [MeasureTheory.Measure.snd] using (bivariateGaussian_snd' ρ hρ_sq)
    have h_map :
        Integrable (fun x : ℝ => ‖x‖ ^ m) (Measure.map Prod.snd (bivariateGaussian ρ)) := by
      simpa [h_map_snd] using h_int_gauss
    change Integrable ((fun x : ℝ => ‖x‖ ^ m) ∘ Prod.snd) (bivariateGaussian ρ)
    exact
      Integrable.comp_measurable (μ := bivariateGaussian ρ) (f := Prod.snd)
        (g := fun x : ℝ => ‖x‖ ^ m) h_map measurable_snd
  -- lift coordinatewise integrability to the product measure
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
  -- the sum is integrable, and `(∑ aᵢ)^m ≤ n^m ∑ aᵢ^m`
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
    apply MeasureTheory.Integrable.mono' h_int_bound
    · apply Continuous.aestronglyMeasurable
      apply Continuous.rpow_const
      · exact (continuous_norm.comp ((continuous_apply i).fst)).add
              (continuous_norm.comp ((continuous_apply i).snd))
      · intro _; right; exact hm_nonneg
    · filter_upwards with xy
      set a : ℝ := ‖(xy i).1‖
      set b : ℝ := ‖(xy i).2‖
      have ha : 0 ≤ a := norm_nonneg _
      have hb : 0 ≤ b := norm_nonneg _
      have hsum_le : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
      have hpow : (a + b) ^ m ≤ (2 * max a b) ^ m :=
        Real.rpow_le_rpow (by linarith) hsum_le hm_nonneg
      have hmul : (2 * max a b) ^ m = (2 : ℝ) ^ m * (max a b) ^ m := by
        have hmax_nonneg : 0 ≤ max a b := le_max_of_le_left ha
        simpa [mul_comm] using (Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hmax_nonneg)
      have hmax_pow_le : (max a b) ^ m ≤ a ^ m + b ^ m := by
        by_cases h : a ≤ b
        · simp only [max_eq_right h]
          have : 0 ≤ a ^ m := Real.rpow_nonneg ha m
          linarith
        · simp only [max_eq_left (le_of_not_ge h)]
          have : 0 ≤ b ^ m := Real.rpow_nonneg hb m
          linarith
      have h2m_nonneg : 0 ≤ (2 : ℝ) ^ m := Real.rpow_nonneg (by norm_num) m
      have hsum_nonneg : 0 ≤ (a + b) ^ m := Real.rpow_nonneg (by linarith) m
      rw [Real.norm_eq_abs, abs_of_nonneg hsum_nonneg]
      calc (a + b) ^ m ≤ (2 * max a b) ^ m := hpow
        _ = (2 : ℝ) ^ m * (max a b) ^ m := hmul
        _ ≤ (2 : ℝ) ^ m * (a ^ m + b ^ m) := by gcongr
  have h_int_sum : Integrable (fun xy : Fin n → ℝ × ℝ =>
      ∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖) ^ m) μn :=
    integrable_finsetSum _ (fun i _ => h_int_sum_i i)
  -- `(∑ aᵢ)^m ≤ n^m ∑ aᵢ^m`
  have h_int_pow : Integrable (fun xy : Fin n → ℝ × ℝ =>
      (∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖))^m) μn := by
    have h_bound : Integrable (fun xy : Fin n → ℝ × ℝ =>
        (n : ℝ) ^ m * ∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖) ^ m) μn :=
      h_int_sum.const_mul ((n : ℝ) ^ m)
    apply MeasureTheory.Integrable.mono' h_bound
    · apply Continuous.aestronglyMeasurable
      apply Continuous.rpow_const
      · exact continuous_finsetSum _ (fun i _ =>
          (continuous_norm.comp ((continuous_apply i).fst)).add
          (continuous_norm.comp ((continuous_apply i).snd)))
      · intro _; right; exact hm_nonneg
    · filter_upwards with xy
      have h_term_nonneg : ∀ i : Fin n, 0 ≤ ‖(xy i).1‖ + ‖(xy i).2‖ := by
        intro i; linarith [norm_nonneg (xy i).1, norm_nonneg (xy i).2]
      have h_sum_nonneg : 0 ≤ ∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖) := by
        apply Finset.sum_nonneg; intro i _; exact h_term_nonneg i
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h_sum_nonneg m)]
      -- bound the sum by `n` times its largest term
      have hn_pos : 0 < n := Nat.pos_of_ne_zero hzero
      have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn_pos⟩, by simp⟩
      obtain ⟨i0, _hi0, hmax⟩ := Finset.exists_max_image Finset.univ
        (fun i => ‖(xy i).1‖ + ‖(xy i).2‖) hne
      have hsum_le : (∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖)) ≤
          (n : ℝ) * (‖(xy i0).1‖ + ‖(xy i0).2‖) := by
        have hsum : (∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖)) ≤
            Finset.univ.card • (‖(xy i0).1‖ + ‖(xy i0).2‖) :=
          Finset.sum_le_card_nsmul Finset.univ _ _ (fun i hi => hmax i hi)
        simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
        exact hsum
      have hpow : (∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖)) ^ m ≤
          ((n : ℝ) * (‖(xy i0).1‖ + ‖(xy i0).2‖)) ^ m :=
        Real.rpow_le_rpow h_sum_nonneg hsum_le hm_nonneg
      have hmul : ((n : ℝ) * (‖(xy i0).1‖ + ‖(xy i0).2‖)) ^ m =
          (n : ℝ) ^ m * (‖(xy i0).1‖ + ‖(xy i0).2‖) ^ m := by
        exact Real.mul_rpow (by positivity) (h_term_nonneg i0)
      have hterm_le : (‖(xy i0).1‖ + ‖(xy i0).2‖) ^ m ≤
          ∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖) ^ m :=
        Finset.single_le_sum (fun i _ => Real.rpow_nonneg (h_term_nonneg i) m) (by simp)
      have hn_nonneg : 0 ≤ (n : ℝ) ^ m := Real.rpow_nonneg (by positivity) m
      calc (∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖)) ^ m
          ≤ ((n : ℝ) * (‖(xy i0).1‖ + ‖(xy i0).2‖)) ^ m := hpow
        _ = (n : ℝ) ^ m * (‖(xy i0).1‖ + ‖(xy i0).2‖) ^ m := hmul
        _ ≤ (n : ℝ) ^ m * ∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖) ^ m := by
            exact mul_le_mul_of_nonneg_left hterm_le hn_nonneg
  have h_int_one_plus : Integrable (fun xy : Fin n → ℝ × ℝ =>
      1 + (∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖))^m) μn :=
    Integrable.add (integrable_const (1 : ℝ)) h_int_pow
  exact h_int_one_plus.const_mul C

/-- Each term `|xⱼ| + |yⱼ|` is at most `∑ₖ (|xₖ| + |yₖ|)`. -/
lemma bivariate_sum_single_le {n : ℕ} (xy : Fin n → ℝ × ℝ) (j : Fin n) :
    ‖(xy j).1‖ + ‖(xy j).2‖ ≤ ∑ k : Fin n, (‖(xy k).1‖ + ‖(xy k).2‖) :=
  Finset.single_le_sum (f := fun k => ‖(xy k).1‖ + ‖(xy k).2‖)
    (fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ j)

-- Elementary inequalities used in `polynomial_domination_bound` and
-- `gradient_polynomial_domination_bound`
private lemma poly_dom_aux1 {C x : ℝ} (hC : 0 < C) (hx : 0 ≤ x) :
    (3 * C + 1) * (1 + x) ≥ (3 * C + 1) * 1 := by
  have : 1 + x ≥ 1 := by linarith
  exact mul_le_mul_of_nonneg_left this (by linarith)

private lemma poly_dom_aux2 {C S Sm1 Sm2 : ℝ} (hC : 0 < C) (hS_le : S ≤ Sm2) (hSm1_le : Sm1 ≤ Sm2) :
    C * S + 2 * C * Sm1 ≤ C * Sm2 + 2 * C * Sm2 := by
  have h1 : C * S ≤ C * Sm2 := mul_le_mul_of_nonneg_left hS_le (le_of_lt hC)
  have h2 : 2 * C * Sm1 ≤ 2 * C * Sm2 := mul_le_mul_of_nonneg_left hSm1_le (by linarith)
  linarith

private lemma poly_dom_aux3 {C x : ℝ} (_hC : 0 < C) (hx : 0 ≤ x) :
    3 * C * x ≤ (3 * C + 1) * x := by
  have : 3 * C ≤ 3 * C + 1 := by linarith
  exact mul_le_mul_of_nonneg_right this hx

private lemma poly_dom_aux4 {C x : ℝ} (hC : 0 < C) (_hx : 0 ≤ x) :
    (3 * C + 1) * x ≤ (3 * C + 1) * (1 + x) := by
  have : x ≤ 1 + x := by linarith
  exact mul_le_mul_of_nonneg_left this (by linarith)

private lemma poly_dom_aux5 {C x : ℝ} (hC : 0 < C) (hx : 0 ≤ x) :
    (6 * C + 1) * (1 + x) ≥ (6 * C + 1) * 1 := by
  have : 1 + x ≥ 1 := by linarith
  exact mul_le_mul_of_nonneg_left this (by linarith)

private lemma poly_dom_aux6 {C x : ℝ} (hC : 0 < C) (h1_le : 1 ≤ x) :
    2 * C + 4 * C * x ≤ 2 * C * x + 4 * C * x := by
  have : 2 * C ≤ 2 * C * x := by
    have : 2 * C * 1 ≤ 2 * C * x := mul_le_mul_of_nonneg_left h1_le (by linarith)
    linarith
  linarith

private lemma poly_dom_aux7 {C x : ℝ} (hC : 0 < C) (hx : 0 ≤ x) :
    6 * C * x ≤ (6 * C + 1) * (1 + x) := by
  have h1 : 6 * C * x ≤ (6 * C + 1) * x := by
    have : 6 * C ≤ 6 * C + 1 := by linarith
    exact mul_le_mul_of_nonneg_right this hx
  have h2 : (6 * C + 1) * x ≤ (6 * C + 1) * (1 + x) := by
    have : x ≤ 1 + x := by linarith
    exact mul_le_mul_of_nonneg_left this (by linarith)
  linarith

/-- `C S (1 + 2 S^m) ≤ (3C + 1)(1 + S^(m+2))` for `C > 0`, `m ≥ 0`, `S ≥ 0`. -/
lemma polynomial_domination_bound {C m S : ℝ} (hC : 0 < C) (hm : 0 ≤ m) (hS : 0 ≤ S) :
    C * S * (1 + 2 * S^m) ≤ (3 * C + 1) * (1 + S^(m + 2)) := by
  have hSm_nn : 0 ≤ S^m := Real.rpow_nonneg hS m
  have hSm2_nn : 0 ≤ S^(m + 2) := Real.rpow_nonneg hS (m + 2)
  by_cases hS1 : S ≤ 1
  · have hSm_le1 : S^m ≤ 1 := Real.rpow_le_one hS hS1 hm
    -- `C S (1 + 2 S^m) ≤ 3C ≤ (3C + 1)(1 + S^(m+2))`
    have hCS_le : C * S ≤ C * 1 := mul_le_mul_of_nonneg_left hS1 (le_of_lt hC)
    have h12Sm : 1 + 2 * S^m ≤ 3 := by linarith
    have h12Sm_nn : 0 ≤ 1 + 2 * S^m := by linarith
    have h1 : C * S * (1 + 2 * S^m) ≤ C * 1 * 3 :=
      mul_le_mul hCS_le h12Sm h12Sm_nn (by linarith : C * 1 ≥ 0)
    have h2 : (3 * C + 1) * (1 + S^(m + 2)) ≥ (3 * C + 1) * 1 := poly_dom_aux1 hC hSm2_nn
    linarith
  · push Not at hS1
    have hS1' : 1 ≤ S := le_of_lt hS1
    have hS_le_m2 : S ≤ S^(m + 2) := by
      calc S = S^(1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ S^(m + 2) := Real.rpow_le_rpow_of_exponent_le hS1' (by linarith)
    have hS_pos' : 0 < S := lt_of_lt_of_le (by linarith : (0:ℝ) < 1) hS1'
    have hS_Sm : S * S^m = S^(m + 1) := by
      have h1 : S * S^m = S^(1 : ℝ) * S^m := by rw [Real.rpow_one]
      rw [h1, ← Real.rpow_add hS_pos']
      ring_nf
    have hSm1_le : S^(m + 1) ≤ S^(m + 2) := Real.rpow_le_rpow_of_exponent_le hS1' (by linarith)
    calc C * S * (1 + 2 * S^m)
        = C * S + 2 * C * (S * S^m) := by ring
      _ = C * S + 2 * C * S^(m + 1) := by rw [hS_Sm]
      _ ≤ C * S^(m + 2) + 2 * C * S^(m + 2) := poly_dom_aux2 hC hS_le_m2 hSm1_le
      _ = 3 * C * S^(m + 2) := by ring
      _ ≤ (3 * C + 1) * S^(m + 2) := poly_dom_aux3 hC hSm2_nn
      _ ≤ (3 * C + 1) * (1 + S^(m + 2)) := poly_dom_aux4 hC hSm2_nn

/-- `(1 + r) C (1 + 2 S^m) ≤ (6C + 1)(1 + S^(m+2))` for `0 ≤ r < 1`, `C > 0`, `m ≥ 0`, `S ≥ 0`. -/
lemma gradient_polynomial_domination_bound {C m S ρ_abs : ℝ}
    (hC : 0 < C) (hm : 0 ≤ m) (hS : 0 ≤ S) (hρ_nn : 0 ≤ ρ_abs) (hρ : ρ_abs < 1) :
    (1 + ρ_abs) * C * (1 + 2 * S^m) ≤ (6 * C + 1) * (1 + S^(m + 2)) := by
  have hSm_nn : 0 ≤ S^m := Real.rpow_nonneg hS m
  have hSm2_nn : 0 ≤ S^(m + 2) := Real.rpow_nonneg hS (m + 2)
  have h1ρ : 1 + ρ_abs < 2 := by linarith
  have h1ρ_pos : 0 ≤ 1 + ρ_abs := by linarith
  -- `(1 + r) C ≤ 2C`
  have hρC_le : (1 + ρ_abs) * C ≤ 2 * C := by
    have : (1 + ρ_abs) ≤ 2 := by linarith
    exact mul_le_mul_of_nonneg_right this (le_of_lt hC)
  have h12Sm_nn : 0 ≤ 1 + 2 * S^m := by linarith
  have h_bound : (1 + ρ_abs) * C * (1 + 2 * S^m) ≤ 2 * C * (1 + 2 * S^m) :=
    mul_le_mul_of_nonneg_right hρC_le h12Sm_nn
  by_cases hS1 : S ≤ 1
  · have hSm_le1 : S^m ≤ 1 := Real.rpow_le_one hS hS1 hm
    have h12Sm_le3 : 1 + 2 * S^m ≤ 3 := by linarith
    have h1 : 2 * C * (1 + 2 * S^m) ≤ 2 * C * 3 := mul_le_mul_of_nonneg_left h12Sm_le3 (by linarith)
    have h2 : (6 * C + 1) * (1 + S^(m + 2)) ≥ (6 * C + 1) * 1 := poly_dom_aux5 hC hSm2_nn
    linarith
  · push Not at hS1
    have hS1' : 1 ≤ S := le_of_lt hS1
    have hm_le_m2 : S^m ≤ S^(m + 2) := Real.rpow_le_rpow_of_exponent_le hS1' (by linarith)
    have h1_le_m2 : 1 ≤ S^(m + 2) := Real.one_le_rpow hS1' (by linarith)
    have h12Sm_le : 1 + 2 * S^m ≤ 1 + 2 * S^(m + 2) := by linarith
    have h1 : 2 * C * (1 + 2 * S^m) ≤ 2 * C * (1 + 2 * S^(m + 2)) :=
      mul_le_mul_of_nonneg_left h12Sm_le (by linarith)
    have h2 : 2 * C * (1 + 2 * S^(m + 2)) ≤ 6 * C * S^(m + 2) := by
      calc 2 * C * (1 + 2 * S^(m + 2))
          = 2 * C + 4 * C * S^(m + 2) := by ring
        _ ≤ 2 * C * S^(m + 2) + 4 * C * S^(m + 2) := poly_dom_aux6 hC h1_le_m2
        _ = 6 * C * S^(m + 2) := by ring
    have h3 : 6 * C * S^(m + 2) ≤ (6 * C + 1) * (1 + S^(m + 2)) := poly_dom_aux7 hC hSm2_nn
    linarith

/-! ### Measurability of partial gradients

For `F` with `(x, y) ↦ F x y` of class `C¹`, the partial gradients of `F`, evaluated at the
coordinate projections of `xy` (in either order), are a.e. strongly measurable. All four cases
reduce to `aestronglyMeasurable_gradient_core`.
-/

/-- Continuity of `xy ↦ Prod.fst ∘ xy`. -/
private lemma continuous_fst_comp {n : ℕ} :
    Continuous (fun xy : Fin n → ℝ × ℝ => Prod.fst ∘ xy) :=
  continuous_pi fun j => continuous_fst.comp (continuous_apply j)

/-- Continuity of `xy ↦ Prod.snd ∘ xy`. -/
private lemma continuous_snd_comp {n : ℕ} :
    Continuous (fun xy : Fin n → ℝ × ℝ => Prod.snd ∘ xy) :=
  continuous_pi fun j => continuous_snd.comp (continuous_apply j)

/-- A partial-gradient expression that equals the derivative of `(x, y) ↦ F x y`, applied to a
fixed vector, at a continuous function of `xy` is a.e. strongly measurable, since the derivative
of a `C¹` function is continuous. -/
private lemma aestronglyMeasurable_gradient_core {n : ℕ}
    (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (hF_c1 : ContDiff ℝ 1 (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F p.1 p.2))
    (μn : MeasureTheory.Measure (Fin n → ℝ × ℝ))
    (pair_map : (Fin n → ℝ × ℝ) → (Fin n → ℝ) × (Fin n → ℝ))
    (h_pair_cont : Continuous pair_map)
    (fderiv_vec : (Fin n → ℝ) × (Fin n → ℝ))
    (grad_expr : (Fin n → ℝ × ℝ) → ℝ)
    (h_eq : ∀ xy, grad_expr xy =
                  fderiv ℝ (fun q : (Fin n → ℝ) × (Fin n → ℝ) => F q.1 q.2) (pair_map xy) fderiv_vec) :
    AEStronglyMeasurable grad_expr μn := by
  have h_fderiv_cont : Continuous (fderiv ℝ (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F p.1 p.2)) :=
    hF_c1.continuous_fderiv (by norm_num)
  have h_eval_cont : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      fderiv ℝ (fun q : (Fin n → ℝ) × (Fin n → ℝ) => F q.1 q.2) p fderiv_vec) :=
    h_fderiv_cont.clm_apply continuous_const
  have h_eq_func : grad_expr = (fun p => fderiv ℝ (fun q => F q.1 q.2) p fderiv_vec) ∘ pair_map := by
    ext xy; exact h_eq xy
  rw [h_eq_func]
  exact (h_eval_cont.comp h_pair_cont).aestronglyMeasurable

/-- The partial gradient of `F` in the second argument: `∂ᵢ^y F(x, y)` is the derivative of
`(x, y) ↦ F x y` at `(x, y)` applied to `(0, eᵢ)`. -/
private lemma gradient_y_chain_rule {n : ℕ}
    (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (hF_c1 : ContDiff ℝ 1 (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F p.1 p.2))
    (x y : Fin n → ℝ) (i : Fin n) :
    gradient' (fun y' => F x y') y i =
    fderiv ℝ (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F p.1 p.2) (x, y) (0, Pi.single i 1) := by
  have hF_diff : Differentiable ℝ (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F p.1 p.2) :=
    hF_c1.differentiable (by norm_num)
  have hFxy_c1 : ContDiff ℝ 1 (fun y' => F x y') := by
    have : (fun y' => F x y') = (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F p.1 p.2) ∘ (fun y' => (x, y')) :=
      by ext y'; simp
    rw [this]; exact hF_c1.comp (contDiff_const.prodMk contDiff_id)
  rw [gradient'_apply_eq_fderiv_pi_single (fun y' => F x y') y (hFxy_c1.differentiable_one.differentiableAt) i]
  have h_chain : fderiv ℝ (fun y' => F x y') y =
      (fderiv ℝ (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F p.1 p.2) (x, y)).comp
      (ContinuousLinearMap.inr ℝ (Fin n → ℝ) (Fin n → ℝ)) := by
    have h_comp : (fun y' => F x y') =
        (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F p.1 p.2) ∘ (fun y' => (x, y')) := by ext y'; simp
    rw [h_comp]
    have h_pair_hasFDeriv : HasFDerivAt (fun y' : Fin n → ℝ => (x, y'))
        (ContinuousLinearMap.inr ℝ (Fin n → ℝ) (Fin n → ℝ)) y := by
      have h1 : HasFDerivAt (fun _ : Fin n → ℝ => x) (0 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) y :=
        hasFDerivAt_const x y
      have h2 : HasFDerivAt (fun y' : Fin n → ℝ => y') (ContinuousLinearMap.id ℝ (Fin n → ℝ)) y :=
        hasFDerivAt_id y
      change HasFDerivAt (fun y' : Fin n → ℝ => (x, y'))
        ((0 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).prod
          (ContinuousLinearMap.id ℝ (Fin n → ℝ))) y
      exact h1.prodMk h2
    have h_pair_diff : DifferentiableAt ℝ (fun y' : Fin n → ℝ => (x, y')) y :=
      h_pair_hasFDeriv.differentiableAt
    rw [fderiv_comp y (hF_diff (x, y)) h_pair_diff, h_pair_hasFDeriv.fderiv]
  rw [h_chain]; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]

/-- The partial gradient of `F` in the first argument: `∂ᵢ^x F(x, y)` is the derivative of
`(x, y) ↦ F x y` at `(x, y)` applied to `(eᵢ, 0)`. -/
private lemma gradient_x_chain_rule {n : ℕ}
    (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (hF_c1 : ContDiff ℝ 1 (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F p.1 p.2))
    (x y : Fin n → ℝ) (i : Fin n) :
    gradient' (fun x' => F x' y) x i =
    fderiv ℝ (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F p.1 p.2) (x, y) (Pi.single i 1, 0) := by
  have hF_diff : Differentiable ℝ (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F p.1 p.2) :=
    hF_c1.differentiable (by norm_num)
  have hFxy_c1 : ContDiff ℝ 1 (fun x' => F x' y) := by
    have : (fun x' => F x' y) = (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F p.1 p.2) ∘ (fun x' => (x', y)) :=
      by ext x'; simp
    rw [this]; exact hF_c1.comp (ContDiff.prodMk contDiff_id contDiff_const)
  rw [gradient'_apply_eq_fderiv_pi_single (fun x' => F x' y) x (hFxy_c1.differentiable_one.differentiableAt) i]
  have h_chain : fderiv ℝ (fun x' => F x' y) x =
      (fderiv ℝ (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F p.1 p.2) (x, y)).comp
      (ContinuousLinearMap.inl ℝ (Fin n → ℝ) (Fin n → ℝ)) := by
    have h_comp : (fun x' => F x' y) =
        (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F p.1 p.2) ∘ (fun x' => (x', y)) := by ext x'; simp
    rw [h_comp]
    have h_pair_hasFDeriv : HasFDerivAt (fun x' : Fin n → ℝ => (x', y))
        (ContinuousLinearMap.inl ℝ (Fin n → ℝ) (Fin n → ℝ)) x := by
      have h1 : HasFDerivAt (fun x' : Fin n → ℝ => x') (ContinuousLinearMap.id ℝ (Fin n → ℝ)) x :=
        hasFDerivAt_id x
      have h2 : HasFDerivAt (fun _ : Fin n → ℝ => y) (0 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) x :=
        hasFDerivAt_const y x
      change HasFDerivAt (fun x' : Fin n → ℝ => (x', y))
        ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod
          (0 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) x
      exact h1.prodMk h2
    have h_pair_diff : DifferentiableAt ℝ (fun x' : Fin n → ℝ => (x', y)) x :=
      h_pair_hasFDeriv.differentiableAt
    rw [fderiv_comp x (hF_diff (x, y)) h_pair_diff, h_pair_hasFDeriv.fderiv]
  rw [h_chain]; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]

/-- For `C¹` `F`, `xy ↦ ∂ᵢ^y F(x, y)` is a.e. strongly measurable, where `x = Prod.fst ∘ xy` and
`y = Prod.snd ∘ xy`. -/
lemma aestronglyMeasurable_gradient_bivariate {n : ℕ}
    (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (hF_c1 : ContDiff ℝ 1 (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F p.1 p.2))
    (μn : MeasureTheory.Measure (Fin n → ℝ × ℝ)) (i : Fin n) :
    AEStronglyMeasurable (fun xy : Fin n → ℝ × ℝ =>
      gradient' (fun y' => F (Prod.fst ∘ xy) y') (Prod.snd ∘ xy) i) μn :=
  aestronglyMeasurable_gradient_core F hF_c1 μn
    (fun xy => (Prod.fst ∘ xy, Prod.snd ∘ xy))
    (continuous_prodMk.mpr ⟨continuous_fst_comp, continuous_snd_comp⟩)
    (0, Pi.single i 1)
    (fun xy => gradient' (fun y' => F (Prod.fst ∘ xy) y') (Prod.snd ∘ xy) i)
    (fun xy => gradient_y_chain_rule F hF_c1 (Prod.fst ∘ xy) (Prod.snd ∘ xy) i)

/-- For `C¹` `F`, `xy ↦ ∂ᵢ^x F(x, y)` is a.e. strongly measurable, where `x = Prod.fst ∘ xy` and
`y = Prod.snd ∘ xy`. -/
lemma aestronglyMeasurable_gradient_x_bivariate {n : ℕ}
    (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (hF_c1 : ContDiff ℝ 1 (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F p.1 p.2))
    (μn : MeasureTheory.Measure (Fin n → ℝ × ℝ)) (i : Fin n) :
    AEStronglyMeasurable (fun xy : Fin n → ℝ × ℝ =>
      gradient' (fun x' => F x' (Prod.snd ∘ xy)) (Prod.fst ∘ xy) i) μn :=
  aestronglyMeasurable_gradient_core F hF_c1 μn
    (fun xy => (Prod.fst ∘ xy, Prod.snd ∘ xy))
    (continuous_prodMk.mpr ⟨continuous_fst_comp, continuous_snd_comp⟩)
    (Pi.single i 1, 0)
    (fun xy => gradient' (fun x' => F x' (Prod.snd ∘ xy)) (Prod.fst ∘ xy) i)
    (fun xy => gradient_x_chain_rule F hF_c1 (Prod.fst ∘ xy) (Prod.snd ∘ xy) i)

/-- For `C¹` `F`, `xy ↦ ∂ᵢ^y F(y, x)` (the second argument evaluated at `x`) is a.e. strongly
measurable, where `x = Prod.fst ∘ xy` and `y = Prod.snd ∘ xy`. -/
lemma aestronglyMeasurable_gradient_y_swap {n : ℕ}
    (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (hF_c1 : ContDiff ℝ 1 (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F p.1 p.2))
    (μn : MeasureTheory.Measure (Fin n → ℝ × ℝ)) (i : Fin n) :
    AEStronglyMeasurable (fun xy : Fin n → ℝ × ℝ =>
      gradient' (fun y' => F (Prod.snd ∘ xy) y') (Prod.fst ∘ xy) i) μn :=
  aestronglyMeasurable_gradient_core F hF_c1 μn
    (fun xy => (Prod.snd ∘ xy, Prod.fst ∘ xy))
    (continuous_prodMk.mpr ⟨continuous_snd_comp, continuous_fst_comp⟩)
    (0, Pi.single i 1)
    (fun xy => gradient' (fun y' => F (Prod.snd ∘ xy) y') (Prod.fst ∘ xy) i)
    (fun xy => gradient_y_chain_rule F hF_c1 (Prod.snd ∘ xy) (Prod.fst ∘ xy) i)

/-- For `C¹` `F`, `xy ↦ ∂ᵢ^x F(y, x)` (the first argument evaluated at `y`) is a.e. strongly
measurable, where `x = Prod.fst ∘ xy` and `y = Prod.snd ∘ xy`. -/
lemma aestronglyMeasurable_gradient_x_swap {n : ℕ}
    (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (hF_c1 : ContDiff ℝ 1 (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F p.1 p.2))
    (μn : MeasureTheory.Measure (Fin n → ℝ × ℝ)) (i : Fin n) :
    AEStronglyMeasurable (fun xy : Fin n → ℝ × ℝ =>
      gradient' (fun x' => F x' (Prod.fst ∘ xy)) (Prod.snd ∘ xy) i) μn :=
  aestronglyMeasurable_gradient_core F hF_c1 μn
    (fun xy => (Prod.snd ∘ xy, Prod.fst ∘ xy))
    (continuous_prodMk.mpr ⟨continuous_snd_comp, continuous_fst_comp⟩)
    (Pi.single i 1, 0)
    (fun xy => gradient' (fun x' => F x' (Prod.fst ∘ xy)) (Prod.snd ∘ xy) i)
    (fun xy => gradient_x_chain_rule F hF_c1 (Prod.snd ∘ xy) (Prod.fst ∘ xy) i)

/-- For `C¹` `F`, the integrand `∂ᵢ^y F(x, y) + ρ ∂ᵢ^x F(x, y)` of the bivariate integration by
parts, with `x = Prod.fst ∘ xy` and `y = Prod.snd ∘ xy`, is a.e. strongly measurable. -/
lemma aestronglyMeasurable_gradient_sum_bivariate {n : ℕ}
    (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (ρ : ℝ)
    (hF_c1 : ContDiff ℝ 1 (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F p.1 p.2))
    (μn : MeasureTheory.Measure (Fin n → ℝ × ℝ)) (i : Fin n) :
    AEStronglyMeasurable (fun xy : Fin n → ℝ × ℝ =>
      gradient' (fun y' => F (Prod.fst ∘ xy) y') (Prod.snd ∘ xy) i +
      ρ * gradient' (fun x' => F x' (Prod.snd ∘ xy)) (Prod.fst ∘ xy) i) μn := by
  apply AEStronglyMeasurable.add
  · exact aestronglyMeasurable_gradient_bivariate F hF_c1 μn i
  · apply AEStronglyMeasurable.mul aestronglyMeasurable_const
    exact aestronglyMeasurable_gradient_x_bivariate F hF_c1 μn i

/-- The `n`-fold product of `bivariateGaussian ρ` (`ρ² ≤ 1`) is invariant under `coordSwap`,
since each factor is invariant under `Prod.swap` (its covariance matrix `[[1, ρ], [ρ, 1]]` is
symmetric under exchanging the coordinates). -/
lemma bivariateGaussian_pi_map_coordSwap {n : ℕ} (ρ : ℝ) (hρ : ρ^2 ≤ 1) :
    (Measure.pi (fun _ : Fin n => bivariateGaussian ρ)).map (@coordSwap n) =
    Measure.pi (fun _ : Fin n => bivariateGaussian ρ) := by
  have h_factor_sym : (bivariateGaussian ρ).map Prod.swap = bivariateGaussian ρ :=
    Gaussian.Borell.bivariateGaussian_map_swap ρ hρ
  have h_eq : @coordSwap n = fun xy i => Prod.swap (xy i) := rfl
  -- `Measure.pi_map_pi`: the image of a product measure under a coordinatewise map
  let μ := fun _ : Fin n => bivariateGaussian ρ
  have h_sigmaFinite : ∀ i : Fin n, SigmaFinite ((μ i).map Prod.swap) := by
    intro i
    rw [h_factor_sym]
    infer_instance
  have h_aemeasurable : ∀ i : Fin n, AEMeasurable Prod.swap (μ i) :=
    fun _ => measurable_swap.aemeasurable
  rw [h_eq]
  rw [Measure.pi_map_pi h_aemeasurable]
  congr 1
  funext i
  exact h_factor_sym

/-- For `|ρ| < 1` and `f` integrable against the `n`-fold product `μn` of `bivariateGaussian ρ`,
`∫ f ∘ coordSwap dμn = ∫ f dμn` (`bivariateGaussian_pi_map_coordSwap`). -/
lemma bivariateGaussian_pi_swap_integral {n : ℕ} (ρ : ℝ) (hρ : |ρ| < 1)
    (f : (Fin n → ℝ × ℝ) → ℝ) (hf : Integrable f (Measure.pi (fun _ : Fin n => bivariateGaussian ρ))) :
    ∫ xy, f (coordSwap xy) ∂(Measure.pi (fun _ : Fin n => bivariateGaussian ρ)) =
    ∫ xy, f xy ∂(Measure.pi (fun _ : Fin n => bivariateGaussian ρ)) := by
  let μn := Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
  have hρ_sq : ρ^2 ≤ 1 := le_of_lt ((sq_lt_one_iff_abs_lt_one ρ).mpr hρ)
  have h_map_eq : μn.map (@coordSwap n) = μn := bivariateGaussian_pi_map_coordSwap ρ hρ_sq
  have hf' : AEStronglyMeasurable f μn := hf.aestronglyMeasurable
  calc ∫ xy, f (coordSwap xy) ∂μn
      = ∫ xy, f xy ∂(μn.map coordSwap) := by
          rw [MeasureTheory.integral_map measurable_coordSwap.aemeasurable]
          rw [h_map_eq]; exact hf'
    _ = ∫ xy, f xy ∂μn := by rw [h_map_eq]

/-- Gaussian integration by parts in the `y`-coordinates: for `|ρ| < 1` and `F` of class `C¹`
with `F` and its partial gradients of polynomial growth,
  `E[Yᵢ F(X, Y)] = E[ρ ∂F/∂xᵢ(X, Y) + ∂F/∂yᵢ(X, Y)]`
for `(X, Y)` distributed as the `n`-fold product of `bivariateGaussian ρ`.

The proof applies the `x`-coordinate version `gaussianIBP_conditional_bivariate` to
`F'(a, b) = F(b, a)` and uses the swap invariance `bivariateGaussian_pi_swap_integral` twice.
-/
lemma gaussianIBP_conditional_bivariate_y {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (ρ : ℝ)
    (hρ : |ρ| < 1)
    (hF_diff_x : ∀ y, Differentiable ℝ (fun x => F x y))
    (hF_diff_y : ∀ x, Differentiable ℝ (fun y => F x y))
    (hF_c1 : ContDiff ℝ 1 (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F p.1 p.2))
    (hF_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x y, ‖F x y‖ ≤ C * (1 + ‖x‖^m + ‖y‖^m))
    (hF_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x y i, ‖gradient' (fun x' => F x' y) x i‖ + ‖gradient' (fun y' => F x y') y i‖ ≤ C * (1 + ‖x‖^m + ‖y‖^m)) :
    let μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
    let x_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).1
    let y_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).2
    ∀ i : Fin n,
    ∫ xy, (y_coords xy i) * F (x_coords xy) (y_coords xy) ∂μn =
    ∫ xy, (ρ * gradient' (fun x => F x (y_coords xy)) (x_coords xy) i +
           gradient' (fun y => F (x_coords xy) y) (y_coords xy) i) ∂μn := by
  intro μn x_coords y_coords i
  /-
  Outline, with `F'(a, b) = F(b, a)`:
  1. By swap invariance, `E[Yᵢ F(X, Y)] = E[Xᵢ F(Y, X)] = E[Xᵢ F'(X, Y)]`.
  2. By the `x`-coordinate integration by parts,
     `E[Xᵢ F'(X, Y)] = E[∂F'/∂xᵢ + ρ ∂F'/∂yᵢ] = E[∂F/∂yᵢ(Y, X) + ρ ∂F/∂xᵢ(Y, X)]`.
  3. By swap invariance again this is `E[∂F/∂yᵢ(X, Y) + ρ ∂F/∂xᵢ(X, Y)]`.
  -/

  let F' : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun a b => F b a

  -- `F'` satisfies the hypotheses of the `x`-coordinate integration by parts
  have hF'_diff_x : ∀ y, Differentiable ℝ (fun x => F' x y) := fun y => hF_diff_y y
  have hF'_diff_y : ∀ x, Differentiable ℝ (fun y => F' x y) := fun x => hF_diff_x x
  have hF_joint : Differentiable ℝ (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F p.1 p.2) :=
    hF_c1.differentiable (by norm_num)
  have hF'_joint : Differentiable ℝ (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F' p.1 p.2) := by
    have h : (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F' p.1 p.2) =
             (fun p => F p.1 p.2) ∘ Prod.swap := by ext p; rfl
    rw [h]
    apply Differentiable.comp hF_joint
    exact Differentiable.prodMk differentiable_snd differentiable_fst
  have hF'_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x y, ‖F' x y‖ ≤ C * (1 + ‖x‖^m + ‖y‖^m) := by
    obtain ⟨C, m, hC, hm, hbound⟩ := hF_growth
    refine ⟨C, m, hC, hm, fun x y => ?_⟩
    calc ‖F' x y‖ = ‖F y x‖ := rfl
      _ ≤ C * (1 + ‖y‖^m + ‖x‖^m) := hbound y x
      _ = C * (1 + ‖x‖^m + ‖y‖^m) := by ring
  have hF'_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x y i, ‖gradient' (fun x' => F' x' y) x i‖ + ‖gradient' (fun y' => F' x y') y i‖ ≤
               C * (1 + ‖x‖^m + ‖y‖^m) := by
    obtain ⟨C, m, hC, hm, hbound⟩ := hF_grad_growth
    refine ⟨C, m, hC, hm, fun x y i => ?_⟩
    -- `∂F'/∂xᵢ(x, y) = ∂F/∂yᵢ(y, x)` and `∂F'/∂yᵢ(x, y) = ∂F/∂xᵢ(y, x)`
    have h1 : gradient' (fun x' => F' x' y) x i = gradient' (fun y' => F y y') x i := rfl
    have h2 : gradient' (fun y' => F' x y') y i = gradient' (fun x' => F x' x) y i := rfl
    rw [h1, h2]
    calc ‖gradient' (fun y' => F y y') x i‖ + ‖gradient' (fun x' => F x' x) y i‖
        = ‖gradient' (fun x' => F x' x) y i‖ + ‖gradient' (fun y' => F y y') x i‖ := by ring
      _ ≤ C * (1 + ‖y‖^m + ‖x‖^m) := hbound y x i
      _ = C * (1 + ‖x‖^m + ‖y‖^m) := by ring

  have h_x_IBP_F' := gaussianIBP_conditional_bivariate F' ρ hρ hF'_diff_x hF'_diff_y hF'_joint
                      hF'_growth hF'_grad_growth i

  -- Step 1: swap invariance on the left-hand side
  have h_swap_x : ∀ xy, x_coords (coordSwap xy) = y_coords xy := fun xy => rfl
  have h_swap_y : ∀ xy, y_coords (coordSwap xy) = x_coords xy := fun xy => rfl

  -- `E[Yᵢ F(X, Y)] = E[Xᵢ F(Y, X)]`
  have h_sym_LHS : ∫ xy, (y_coords xy i) * F (x_coords xy) (y_coords xy) ∂μn =
                   ∫ xy, (x_coords xy i) * F (y_coords xy) (x_coords xy) ∂μn := by
    -- integrable, dominated by a polynomial in `∑ⱼ (|xⱼ| + |yⱼ|)`
    have h_int : Integrable (fun xy => (y_coords xy i) * F (x_coords xy) (y_coords xy)) μn := by
      obtain ⟨C, m, hC_pos, hm_nn, hbound⟩ := hF_growth
      let S : (Fin n → ℝ × ℝ) → ℝ := fun xy => ∑ j : Fin n, (‖(xy j).1‖ + ‖(xy j).2‖)
      have hS_nonneg : ∀ xy, 0 ≤ S xy := fun xy =>
        Finset.sum_nonneg (fun j _ => add_nonneg (norm_nonneg _) (norm_nonneg _))
      have h_poly : Integrable (fun xy => (3 * C + 1) * (1 + (S xy)^(m + 2))) μn :=
        integrable_polynomial_bivariateGaussian' ρ hρ (3 * C + 1) (m + 2) (by linarith)
      apply MeasureTheory.Integrable.mono' h_poly
      · have hF_cont : Continuous (fun xy : Fin n → ℝ × ℝ => F (x_coords xy) (y_coords xy)) := by
          have hx_cont : Continuous x_coords := continuous_pi (fun j => (continuous_apply j).fst)
          have hy_cont : Continuous y_coords := continuous_pi (fun j => (continuous_apply j).snd)
          exact hF_c1.continuous.comp (Continuous.prodMk hx_cont hy_cont)
        exact (((continuous_apply i).snd).mul hF_cont).aestronglyMeasurable
      · filter_upwards with xy
        have hS_pos : 0 ≤ S xy := hS_nonneg xy
        have hy_i_le : ‖y_coords xy i‖ ≤ S xy := calc ‖(xy i).2‖
            ≤ ‖(xy i).1‖ + ‖(xy i).2‖ := le_add_of_nonneg_left (norm_nonneg _)
          _ ≤ S xy := Finset.single_le_sum
              (s := Finset.univ) (f := fun j => ‖(xy j).1‖ + ‖(xy j).2‖)
              (fun j _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ i)
        have hx_norm_le : ‖x_coords xy‖ ≤ S xy := by
          apply (pi_norm_le_iff_of_nonneg hS_pos).mpr; intro j
          calc ‖(xy j).1‖ ≤ ‖(xy j).1‖ + ‖(xy j).2‖ := le_add_of_nonneg_right (norm_nonneg _)
            _ ≤ S xy := Finset.single_le_sum
                (s := Finset.univ) (f := fun k => ‖(xy k).1‖ + ‖(xy k).2‖)
                (fun k _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ j)
        have hy_norm_le : ‖y_coords xy‖ ≤ S xy := by
          apply (pi_norm_le_iff_of_nonneg hS_pos).mpr; intro j
          calc ‖(xy j).2‖ ≤ ‖(xy j).1‖ + ‖(xy j).2‖ := le_add_of_nonneg_left (norm_nonneg _)
            _ ≤ S xy := Finset.single_le_sum
                (s := Finset.univ) (f := fun k => ‖(xy k).1‖ + ‖(xy k).2‖)
                (fun k _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ j)
        have hSm2_nn : 0 ≤ (S xy)^(m + 2) := Real.rpow_nonneg hS_pos (m + 2)
        have hSm_nn : 0 ≤ (S xy)^m := Real.rpow_nonneg hS_pos m
        have hxm_le : ‖x_coords xy‖^m ≤ (S xy)^m := Real.rpow_le_rpow (norm_nonneg _) hx_norm_le hm_nn
        have hym_le : ‖y_coords xy‖^m ≤ (S xy)^m := Real.rpow_le_rpow (norm_nonneg _) hy_norm_le hm_nn
        have hsum_le : 1 + ‖x_coords xy‖^m + ‖y_coords xy‖^m ≤ 1 + (S xy)^m + (S xy)^m := by linarith
        have hsum_nn : 0 ≤ 1 + ‖x_coords xy‖^m + ‖y_coords xy‖^m := by positivity
        calc ‖y_coords xy i * F (x_coords xy) (y_coords xy)‖
            ≤ ‖y_coords xy i‖ * ‖F (x_coords xy) (y_coords xy)‖ := norm_mul_le _ _
          _ ≤ (S xy) * (C * (1 + ‖x_coords xy‖^m + ‖y_coords xy‖^m)) :=
              mul_le_mul hy_i_le (hbound _ _) (norm_nonneg _) hS_pos
          _ ≤ (S xy) * (C * (1 + (S xy)^m + (S xy)^m)) := by
              apply mul_le_mul_of_nonneg_left _ hS_pos
              apply mul_le_mul_of_nonneg_left hsum_le (le_of_lt hC_pos)
          _ = C * (S xy) * (1 + 2 * (S xy)^m) := by ring
          _ ≤ (3 * C + 1) * (1 + (S xy)^(m + 2)) := polynomial_domination_bound hC_pos hm_nn hS_pos
    exact (bivariateGaussian_pi_swap_integral ρ hρ _ h_int).symm

  have h_F_to_F' : ∀ xy, F (y_coords xy) (x_coords xy) = F' (x_coords xy) (y_coords xy) := fun _ => rfl

  -- Step 2: integration by parts in the `x`-coordinates for `F'`
  have h_IBP_applied : ∫ xy, (x_coords xy i) * F' (x_coords xy) (y_coords xy) ∂μn =
      ∫ xy, (gradient' (fun x => F' x (y_coords xy)) (x_coords xy) i +
             ρ * gradient' (fun y => F' (x_coords xy) y) (y_coords xy) i) ∂μn := h_x_IBP_F'

  have h_grad_F'_x : ∀ xy, gradient' (fun x => F' x (y_coords xy)) (x_coords xy) i =
                          gradient' (fun y' => F (y_coords xy) y') (x_coords xy) i := fun _ => rfl
  have h_grad_F'_y : ∀ xy, gradient' (fun y => F' (x_coords xy) y) (y_coords xy) i =
                          gradient' (fun x' => F x' (x_coords xy)) (y_coords xy) i := fun _ => rfl

  -- Step 3: swap invariance on the right-hand side
  have h_sym_RHS : ∫ xy, (gradient' (fun y' => F (y_coords xy) y') (x_coords xy) i +
                         ρ * gradient' (fun x' => F x' (x_coords xy)) (y_coords xy) i) ∂μn =
                  ∫ xy, (gradient' (fun y => F (x_coords xy) y) (y_coords xy) i +
                         ρ * gradient' (fun x => F x (y_coords xy)) (x_coords xy) i) ∂μn := by
    have h_int : Integrable (fun xy => gradient' (fun y' => F (y_coords xy) y') (x_coords xy) i +
                         ρ * gradient' (fun x' => F x' (x_coords xy)) (y_coords xy) i) μn := by
      -- dominated by `(6C + 1)(1 + S^(m+2))` with `S = ∑ⱼ (|xⱼ| + |yⱼ|)`
      obtain ⟨C, m, hC_pos, hm_nn, hgrad_bound⟩ := hF_grad_growth
      let S : (Fin n → ℝ × ℝ) → ℝ := fun xy => ∑ j : Fin n, (‖(xy j).1‖ + ‖(xy j).2‖)
      have hS_nonneg : ∀ xy, 0 ≤ S xy := fun xy =>
        Finset.sum_nonneg (fun j _ => add_nonneg (norm_nonneg _) (norm_nonneg _))
      have h_poly : Integrable (fun xy => (6 * C + 1) * (1 + (S xy)^(m + 2))) μn :=
        integrable_polynomial_bivariateGaussian' ρ hρ (6 * C + 1) (m + 2) (by linarith)
      apply MeasureTheory.Integrable.mono' h_poly
      · apply AEStronglyMeasurable.add
        · exact aestronglyMeasurable_gradient_y_swap F hF_c1 μn i
        · apply AEStronglyMeasurable.mul aestronglyMeasurable_const
          exact aestronglyMeasurable_gradient_x_swap F hF_c1 μn i
      · filter_upwards with xy
        -- `|∂F/∂yᵢ(y, x)| + |ρ| |∂F/∂xᵢ(y, x)| ≤ (1 + |ρ|) C (1 + ‖x‖^m + ‖y‖^m)`
        have hx_norm_le : ‖x_coords xy‖ ≤ S xy := by
          apply (pi_norm_le_iff_of_nonneg (hS_nonneg xy)).mpr
          intro j; calc ‖x_coords xy j‖ = ‖(xy j).1‖ := rfl
            _ ≤ ‖(xy j).1‖ + ‖(xy j).2‖ := le_add_of_nonneg_right (norm_nonneg _)
            _ ≤ S xy := bivariate_sum_single_le xy j
        have hy_norm_le : ‖y_coords xy‖ ≤ S xy := by
          apply (pi_norm_le_iff_of_nonneg (hS_nonneg xy)).mpr
          intro j; calc ‖y_coords xy j‖ = ‖(xy j).2‖ := rfl
            _ ≤ ‖(xy j).1‖ + ‖(xy j).2‖ := le_add_of_nonneg_left (norm_nonneg _)
            _ ≤ S xy := bivariate_sum_single_le xy j
        have hS_pos : 0 ≤ S xy := hS_nonneg xy
        have hSm_nn : 0 ≤ (S xy)^m := Real.rpow_nonneg hS_pos m
        have hym_le : ‖y_coords xy‖^m ≤ (S xy)^m := Real.rpow_le_rpow (norm_nonneg _) hy_norm_le hm_nn
        have hxm_le : ‖x_coords xy‖^m ≤ (S xy)^m := Real.rpow_le_rpow (norm_nonneg _) hx_norm_le hm_nn
        have hg1 : ‖gradient' (fun y' => F (y_coords xy) y') (x_coords xy) i‖ ≤
                   C * (1 + ‖y_coords xy‖^m + ‖x_coords xy‖^m) := by
          have := hgrad_bound (y_coords xy) (x_coords xy) i
          linarith [norm_nonneg (gradient' (fun x' => F x' (x_coords xy)) (y_coords xy) i)]
        have hg2 : ‖gradient' (fun x' => F x' (x_coords xy)) (y_coords xy) i‖ ≤
                   C * (1 + ‖y_coords xy‖^m + ‖x_coords xy‖^m) := by
          have := hgrad_bound (y_coords xy) (x_coords xy) i
          linarith [norm_nonneg (gradient' (fun y' => F (y_coords xy) y') (x_coords xy) i)]
        have hsum_le : 1 + ‖y_coords xy‖^m + ‖x_coords xy‖^m ≤ 1 + (S xy)^m + (S xy)^m := by linarith
        calc ‖gradient' (fun y' => F (y_coords xy) y') (x_coords xy) i +
              ρ * gradient' (fun x' => F x' (x_coords xy)) (y_coords xy) i‖
            ≤ ‖gradient' (fun y' => F (y_coords xy) y') (x_coords xy) i‖ +
              ‖ρ * gradient' (fun x' => F x' (x_coords xy)) (y_coords xy) i‖ := norm_add_le _ _
          _ = ‖gradient' (fun y' => F (y_coords xy) y') (x_coords xy) i‖ +
              |ρ| * ‖gradient' (fun x' => F x' (x_coords xy)) (y_coords xy) i‖ := by
              simp_rw [norm_mul, Real.norm_eq_abs]
          _ ≤ C * (1 + ‖y_coords xy‖^m + ‖x_coords xy‖^m) +
              |ρ| * (C * (1 + ‖y_coords xy‖^m + ‖x_coords xy‖^m)) := by
              apply add_le_add hg1
              apply mul_le_mul_of_nonneg_left hg2 (abs_nonneg _)
          _ = (1 + |ρ|) * C * (1 + ‖y_coords xy‖^m + ‖x_coords xy‖^m) := by ring
          _ ≤ (1 + |ρ|) * C * (1 + (S xy)^m + (S xy)^m) := by
              apply mul_le_mul_of_nonneg_left hsum_le
              apply mul_nonneg (by linarith [abs_nonneg ρ]) (le_of_lt hC_pos)
          _ = (1 + |ρ|) * C * (1 + 2 * (S xy)^m) := by ring
          _ ≤ (6 * C + 1) * (1 + (S xy)^(m + 2)) :=
              gradient_polynomial_domination_bound hC_pos hm_nn hS_pos (abs_nonneg ρ) hρ
    exact (bivariateGaussian_pi_swap_integral ρ hρ _ h_int).symm

  calc ∫ xy, (y_coords xy i) * F (x_coords xy) (y_coords xy) ∂μn
      = ∫ xy, (x_coords xy i) * F (y_coords xy) (x_coords xy) ∂μn := h_sym_LHS
    _ = ∫ xy, (x_coords xy i) * F' (x_coords xy) (y_coords xy) ∂μn := by
        simp only [h_F_to_F']
    _ = ∫ xy, (gradient' (fun x => F' x (y_coords xy)) (x_coords xy) i +
               ρ * gradient' (fun y => F' (x_coords xy) y) (y_coords xy) i) ∂μn := h_IBP_applied
    _ = ∫ xy, (gradient' (fun y' => F (y_coords xy) y') (x_coords xy) i +
               ρ * gradient' (fun x' => F x' (x_coords xy)) (y_coords xy) i) ∂μn := by
        simp only [h_grad_F'_x, h_grad_F'_y]
    _ = ∫ xy, (gradient' (fun y => F (x_coords xy) y) (y_coords xy) i +
               ρ * gradient' (fun x => F x (y_coords xy)) (x_coords xy) i) ∂μn := h_sym_RHS
    _ = ∫ xy, (ρ * gradient' (fun x => F x (y_coords xy)) (x_coords xy) i +
               gradient' (fun y => F (x_coords xy) y) (y_coords xy) i) ∂μn := by
        congr 1; ext xy; ring



end Gaussian
