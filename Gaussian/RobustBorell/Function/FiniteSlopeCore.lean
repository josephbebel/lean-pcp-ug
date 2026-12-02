import Gaussian.Isoperimetry.ContinuityAtZero
import Gaussian.RobustBorell.Route2.ToCdfAffine.TimeRevShiftZero
import Gaussian.RobustBorell.Route2.ToCdfAffine.General
import Gaussian.RobustBorell.CdfAffine.Facts
import Gaussian.RobustBorell.PaperFacts
import Gaussian.RobustBorell.Halfspace.ShiftZero
import Gaussian.RobustBorell.Defect
import Gaussian.RobustBorell.ZeroDefectObstruction

/-!
# Finite-slope core theorems for the one-function robust Borell theorem

The two regimes of the finite-slope (`cdfAffine a 0`) form of Theorem 1.5 of Mossel–Neeman,
*Robust optimality of Gaussian noise stability*, for mean-`1/2` functions, stated with the
deficit `borellDefect1Func n ρ f = borellJ (1/2) (1/2) ρ - J_ρ(f, f)`:

* `robust_gaussian_stability_1_func_borellTex_pos_of_borellDefect`: for positive deficit, the
  power-law bound `C * (δ(f,f) / √(1-ρ))^(1/4 - ε)`;
* `robust_gaussian_stability_1_func_borellTex_zeroDefect_approx`: for zero deficit, arbitrarily
  good `L¹` approximation by finite-slope models;
* `no_exact_zeroDefect_cdfAffine_model`: in dimension `1` there is a zero-deficit function with
  no exact finite-slope representative, so the printed statement fails in the zero-deficit case
  for this family.

The file also proves nonnegativity of the deficit for smooth `f` with values in `[δ, 1-δ]`
(`borellDefect1Func_nonneg_of_uniformInterior_smooth`).
-/

namespace Gaussian.RobustBorell

namespace OneFunc

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

lemma borellDefect1Func_le_of_near_opt
    (f : (Fin n → ℝ) → ℝ) {ρ δ : ℝ}
    (hnear :
      gaussianNoiseStabilityJ' n ρ f f ≥
        borellJ (1 / 2) (1 / 2) ρ - δ) :
    borellDefect1Func n ρ f ≤ δ := by
  rw [borellDefect1Func]
  linarith

lemma borellDefect1Func_rpow_div_sqrt_one_sub_le_of_near_opt
    (f : (Fin n → ℝ) → ℝ) {ρ δ p : ℝ}
    (hρ : 0 < ρ ∧ ρ < 1)
    (hdef_nonneg : 0 ≤ borellDefect1Func n ρ f)
    (hnear :
      gaussianNoiseStabilityJ' n ρ f f ≥
        borellJ (1 / 2) (1 / 2) ρ - δ)
    (hp_nonneg : 0 ≤ p) :
    (borellDefect1Func n ρ f / Real.sqrt (1 - ρ)) ^ p ≤
      (δ / Real.sqrt (1 - ρ)) ^ p := by
  exact rpow_div_sqrt_one_sub_le_of_le hρ hdef_nonneg
    (borellDefect1Func_le_of_near_opt (n := n) f hnear) hp_nonneg

/-- If `f` takes values in `[ε0, 1 - ε0]`, the half-space `H(w,c) ⊆ ℝⁿ⁺¹` has Gaussian measure
`1/2`, and `γ(E(f) △ H(w,c)) ≤ ε < ε0`, then `f` is within `ε` in `L¹` of the zero-shift model
`cdfAffine (epigraphA_ofHalfspace w) 0`. -/
theorem gaussianL1Distance'_cdfAffine_of_timeRev_epigraph_halfspace_bound_shiftZero_of_interior_small
    (ε0 : ℝ) (hε0_pos : 0 < ε0)
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_interior : ∀ x, ε0 ≤ f x ∧ f x ≤ 1 - ε0)
    (w : Fin (n + 1) → ℝ) (c : ℝ)
    (hμ : gaussianMeasure' (n + 1) (halfspaceSet (n := n + 1) w c) = (1 / 2 : ℝ))
    (ε : ℝ) (hε : ε < ε0)
    (hclose :
      gaussianMeasure' (n + 1)
          (symmDiff (epigraphSet (n := n) f) (halfspaceSet (n := n + 1) w c)) ≤ ε) :
    gaussianL1Distance' n f
        (cdfAffine (n := n)
          (epigraphA_ofHalfspace (n := n) w)
          0) ≤ ε :=
  gaussianL1Distance'_cdfAffine_of_epigraph_halfspace_symmDiff_timeRev_shiftZero_of_interior_small
    (n := n) (ε0 := ε0) hε0_pos (f := f) (hf_meas := hf_meas) (hf_interior := hf_interior)
    (w := w) (c := c) (hμ := hμ) (ε := ε) hε hclose

/-- Finite-slope robust Borell bound with the deficit given as `δ`: for `0 < ε < 1/4` there are
`ρ0 < 1` and `C > 0` such that every measurable `f : ℝⁿ → [0,1]` with mean `1/2`, every
`ρ ∈ (max ρ0 0, 1)` and every `δ > 0` with `J_ρ(f, f) ≥ borellJ (1/2) (1/2) ρ - δ` admit `a`
with `‖f - Φ(⟪a, ·⟫)‖_{L¹} ≤ C (δ/√(1-ρ))^{1/4-ε}`. -/
theorem robust_gaussian_stability_1_func_borellTex_pos_aux
    (ε : ℝ) (hε : 0 < ε) (hε_lt : ε < (1 / 4 : ℝ)) :
    ∃ ρ0 C : ℝ, ρ0 < 1 ∧ 0 < C ∧
      ∀ {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ρ δ : ℝ},
        Measurable f →
          (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
            gaussianMean n f = (1 / 2 : ℝ) →
              ρ0 < ρ →
                (0 < ρ ∧ ρ < 1) →
                  0 < δ →
                    gaussianNoiseStabilityJ' n ρ f f ≥
                        borellJ (1 / 2) (1 / 2) ρ - δ →
                      ∃ a : Fin n → ℝ,
                        gaussianL1Distance' n f (cdfAffine (n := n) a 0) ≤
                          C * (δ / Real.sqrt (1 - ρ)) ^ (1 / 4 - ε) := by
  let p : ℝ := borellTexExponent ε
  have hp_pos : 0 < p := borellTexExponent_pos hε_lt
  have hp_nonneg : 0 ≤ p := le_of_lt hp_pos
  rcases robust_gaussian_stability_1_func_borellTex_uniform_epsPerturb_aux
      (ε := ε) hε hε_lt with
    ⟨ρ0, C0, hρ0_lt, hC0_pos, hmain⟩
  refine ⟨ρ0, 2 + C0 * (5 / 4 : ℝ) ^ p, hρ0_lt, ?_, ?_⟩
  · positivity
  · intro n f ρ δ hf_meas hf_range h_mean hρ0 hρ hδ hnear
    let X : ℝ := δ / Real.sqrt (1 - ρ)
    have hsqrt_pos : 0 < Real.sqrt (1 - ρ) := by
      apply Real.sqrt_pos.2
      linarith [hρ.2]
    have hsqrt_lt_one : Real.sqrt (1 - ρ) < 1 := by
      have hnonneg : 0 ≤ 1 - ρ := by linarith [hρ.2]
      nlinarith [Real.sq_sqrt hnonneg, hρ.1]
    have hX_pos : 0 < X := by
      dsimp [X]
      exact div_pos hδ hsqrt_pos
    by_cases hX_small : X < 1
    · have hη : 0 < δ / 8 ∧ δ / 8 < (1 / 2 : ℝ) := by
        constructor
        · linarith
        · have hδ_eq : δ = X * Real.sqrt (1 - ρ) := by
            dsimp [X]
            field_simp [hsqrt_pos.ne']
          rw [hδ_eq]
          nlinarith [hX_small, hsqrt_lt_one]
      have hτ : 0 < X ^ p := by
        exact Real.rpow_pos_of_pos hX_pos p
      rcases hmain (η := δ / 8) (τ := X ^ p) hη hτ
          (n := n) (f := f) (ρ := ρ) (δ := δ)
          hf_meas hf_range h_mean hρ0 hρ hδ hnear with
        ⟨a, ha⟩
      refine ⟨a, ?_⟩
      have hδ_le_X : δ ≤ X := by
        simpa [X] using self_le_div_sqrt_one_sub hρ hδ.le
      have hX_le_pow : X ≤ X ^ p := by
        have hple : p ≤ (1 : ℝ) := by
          dsimp [p, borellTexExponent]
          linarith [hε]
        simpa [Real.rpow_one] using
          (Real.antitone_rpow_of_base_le_one hX_pos hX_small.le hple)
      have hη_le_pow : δ / 8 ≤ X ^ p := by
        linarith
      have hpow_eval :
          (((δ + 2 * (δ / 8)) / Real.sqrt (1 - ρ)) ^ p) =
            (5 / 4 : ℝ) ^ p * X ^ p := by
        have hinner :
            (δ + 2 * (δ / 8)) / Real.sqrt (1 - ρ) = (5 / 4 : ℝ) * X := by
          dsimp [X]
          field_simp [hsqrt_pos.ne']
          ring
        have hfive_nonneg : 0 ≤ (5 / 4 : ℝ) := by
          positivity
        calc
          (((δ + 2 * (δ / 8)) / Real.sqrt (1 - ρ)) ^ p) = ((5 / 4 : ℝ) * X) ^ p := by
            rw [hinner]
          _ = (5 / 4 : ℝ) ^ p * X ^ p := by
            rw [Real.mul_rpow hfive_nonneg (le_of_lt hX_pos)]
      calc
        gaussianL1Distance' n f (cdfAffine (n := n) a 0)
            ≤ δ / 8 + C0 * (((δ + 2 * (δ / 8)) / Real.sqrt (1 - ρ)) ^ p) + X ^ p := ha
        _ = δ / 8 + C0 * ((5 / 4 : ℝ) ^ p * X ^ p) + X ^ p := by
          rw [hpow_eval]
        _ = δ / 8 + (C0 * (5 / 4 : ℝ) ^ p + 1) * X ^ p := by ring
        _ ≤ X ^ p + (C0 * (5 / 4 : ℝ) ^ p + 1) * X ^ p := by
          gcongr
        _ = (2 + C0 * (5 / 4 : ℝ) ^ p) * X ^ p := by ring
    · have hX_ge_one : 1 ≤ X := by
        linarith
      refine ⟨0, ?_⟩
      have hC_ge_one : 1 ≤ 2 + C0 * (5 / 4 : ℝ) ^ p := by
        have hpow_nonneg : 0 ≤ (5 / 4 : ℝ) ^ p := by
          positivity
        nlinarith [hC0_pos, hpow_nonneg]
      exact gaussianL1Distance'_le_mul_rpow_of_range01_cdfAffine_zero_zero
        (n := n) (f := f) hf_range hf_meas hC_ge_one hX_ge_one hp_nonneg

/-- Finite-slope robust Borell bound for positive deficit: for `0 < ε < 1/4` there are `ρ0 < 1`
and `C > 0` such that every measurable `f : ℝⁿ → [0,1]` with mean `1/2` and every
`ρ ∈ (max ρ0 0, 1)` with `δ := borellDefect1Func n ρ f > 0` admit `a` with
`‖f - Φ(⟪a, ·⟫)‖_{L¹} ≤ C (δ/√(1-ρ))^{1/4-ε}`. -/
theorem robust_gaussian_stability_1_func_borellTex_pos_of_borellDefect
    (ε : ℝ) (hε : 0 < ε) (hε_lt : ε < (1 / 4 : ℝ)) :
    ∃ ρ0 C : ℝ, ρ0 < 1 ∧ 0 < C ∧
      ∀ {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ρ : ℝ},
        Measurable f →
          (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
            gaussianMean n f = (1 / 2 : ℝ) →
              ρ0 < ρ →
                (0 < ρ ∧ ρ < 1) →
                  0 < borellDefect1Func n ρ f →
                    ∃ a : Fin n → ℝ,
                      gaussianL1Distance' n f (cdfAffine (n := n) a 0) ≤
                        C * (borellDefect1Func n ρ f / Real.sqrt (1 - ρ)) ^ (1 / 4 - ε) := by
  exact map_borellTex_constants
    (robust_gaussian_stability_1_func_borellTex_pos_aux
      (ε := ε) hε hε_lt)
    (fun {ρ0 C} hmain {n} {f} {ρ} hf_meas hf_range h_mean hρ0 hρ hδ =>
      hmain (n := n) (f := f) (ρ := ρ) (δ := borellDefect1Func n ρ f)
        hf_meas hf_range h_mean hρ0 hρ hδ
        (near_opt_of_borellDefect1Func (n := n) (ρ := ρ) (f := f)))

/-- Zero-deficit case: with `ρ0` as in the positive-deficit theorem, a measurable
`f : ℝⁿ → [0,1]` with mean `1/2` and `borellDefect1Func n ρ f = 0` is approximated within any
`τ > 0` in `L¹` by some model `Φ(⟪a, ·⟫)`. The proof applies the `δ`-form of the bound with
`δ` chosen so that `C (δ/√(1-ρ))^{1/4-ε} = τ`. -/
theorem robust_gaussian_stability_1_func_borellTex_zeroDefect_approx
    (ε : ℝ) (hε : 0 < ε) (hε_lt : ε < (1 / 4 : ℝ)) :
    ∃ ρ0 C : ℝ, ρ0 < 1 ∧ 0 < C ∧
      ∀ {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ρ : ℝ},
        Measurable f →
          (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
            gaussianMean n f = (1 / 2 : ℝ) →
              ρ0 < ρ →
                (0 < ρ ∧ ρ < 1) →
                  borellDefect1Func n ρ f = 0 →
                    ∀ {τ : ℝ}, 0 < τ →
                      ∃ a : Fin n → ℝ,
                        gaussianL1Distance' n f (cdfAffine (n := n) a 0) ≤ τ := by
  let p : ℝ := borellTexExponent ε
  have hp_pos : 0 < p := borellTexExponent_pos hε_lt
  have hp_ne : p ≠ 0 := ne_of_gt hp_pos
  rcases robust_gaussian_stability_1_func_borellTex_pos_aux
      (ε := ε) hε hε_lt with
    ⟨ρ0, C, hρ0_lt, hC_pos, hmain⟩
  refine ⟨ρ0, C, hρ0_lt, hC_pos, ?_⟩
  intro n f ρ hf_meas hf_range h_mean hρ0 hρ hdef τ hτ
  have hsqrt_pos : 0 < Real.sqrt (1 - ρ) := by
    apply Real.sqrt_pos.2
    linarith [hρ.2]
  let q : ℝ := 1 / p
  let δτ : ℝ := (τ / C) ^ q * Real.sqrt (1 - ρ)
  have hδτ_pos : 0 < δτ := by
    dsimp [δτ, q]
    apply mul_pos
    · exact Real.rpow_pos_of_pos (div_pos hτ hC_pos) _
    · exact hsqrt_pos
  have hstab_eq : gaussianNoiseStabilityJ' n ρ f f = borellJ (1 / 2) (1 / 2) ρ := by
    simp [borellDefect1Func] at hdef
    linarith
  have hnear_δτ :
      gaussianNoiseStabilityJ' n ρ f f ≥
        borellJ (1 / 2) (1 / 2) ρ - δτ := by
    rw [hstab_eq]
    linarith
  rcases hmain (n := n) (f := f) (ρ := ρ) (δ := δτ)
      hf_meas hf_range h_mean hρ0 hρ hδτ_pos hnear_δτ with
    ⟨a, ha⟩
  refine ⟨a, ?_⟩
  have hratio :
      δτ / Real.sqrt (1 - ρ) = (τ / C) ^ q := by
    dsimp [δτ]
    field_simp [hsqrt_pos.ne']
  have hqp : q * p = 1 := by
    dsimp [q]
    field_simp [hp_ne]
  have hpow_eval : C * (δτ / Real.sqrt (1 - ρ)) ^ p = τ := by
    rw [hratio, ← Real.rpow_mul (le_of_lt (div_pos hτ hC_pos)), hqp, Real.rpow_one]
    field_simp [hC_pos.ne']
  simpa [p] using ha.trans_eq hpow_eval

/-- The finite-slope zero-deficit statement is false: for every `ρ ∈ (0,1)` there is a
measurable `f : ℝ → [0,1]` with mean `1/2` and zero deficit whose `L¹` distance to every model
`Φ(a x)` is positive. -/
theorem no_exact_zeroDefect_cdfAffine_model
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) :
    ¬ (∀ {f : (Fin 1 → ℝ) → ℝ},
          Measurable f →
            (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
              gaussianMean 1 f = (1 / 2 : ℝ) →
                borellDefect1Func 1 ρ f = 0 →
                  ∃ a : Fin 1 → ℝ,
                    gaussianL1Distance' 1 f (cdfAffine (n := 1) a 0) = 0) := by
  intro hexact
  rcases exists_zeroDefect_function_with_no_exact_cdfAffine_model (ρ := ρ) hρ with
    ⟨f, hf_meas, hf_range, h_mean, hdef, hsep⟩
  rcases hexact hf_meas hf_range h_mean hdef with ⟨a, ha⟩
  have hpos : 0 < gaussianL1Distance' 1 f (cdfAffine (n := 1) a 0) := hsep a
  linarith

/-- The deficit is nonnegative for mean-`1/2` functions `f` with values in `[δ, 1-δ]`
(`0 < δ ≤ 1/2`) that are `C³` with polynomially growing first, second and third derivatives;
this is Borell's inequality `J_ρ(f, f) ≤ borellJ (1/2) (1/2) ρ`. -/
lemma borellDefect1Func_nonneg_of_uniformInterior_smooth
    (f : (Fin n → ℝ) → ℝ)
    (δ : ℝ) (hδ : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (hf_range : ∀ x, δ ≤ f x ∧ f x ≤ 1 - δ)
    (hf_meas : Measurable f) (hf_smooth : ContDiff ℝ 3 f)
    (hf_cont : Continuous f)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖ ^ m))
    (hf_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖gradient' (gradient' f · i) y j‖ ≤ C * (1 + ‖y‖ ^ m))
    (hf_third_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k y, ‖gradient' (gradient' (gradient' f · i) · j) y k‖ ≤ C * (1 + ‖y‖ ^ m))
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (h_mean : gaussianMean n f = (1 / 2 : ℝ)) :
    0 ≤ borellDefect1Func n ρ f := by
  have hμf : 0 < gaussianMean n f ∧ gaussianMean n f < 1 := by
    rw [h_mean]
    norm_num
  have hJ_le :
      gaussianNoiseStabilityJ' n ρ f f ≤ borellJ (gaussianMean n f) (gaussianMean n f) ρ :=
    noiseStability_truncated_le_borellJ (n := n) (f := f)
      (δ := δ) hδ hδ_half hf_range hf_meas hf_smooth hf_cont
      hf_grad_growth hf_hess_growth hf_third_growth ρ hρ hμf
  rw [h_mean] at hJ_le
  simp [borellDefect1Func]
  linarith

end

end OneFunc

end Gaussian.RobustBorell
