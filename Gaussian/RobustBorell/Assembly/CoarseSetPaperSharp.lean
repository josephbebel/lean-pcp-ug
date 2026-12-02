import Gaussian.RobustBorell.Sets.ExplicitTimeReversal.Main
import Gaussian.RobustBorell.Sets.ExplicitTimeReversal.Wrappers

/-!
# Robust Borell inequality for sets: a coarse `∃ C` form

This file derives, from the time-reversal form
`Gaussian.RobustBorell.robust_gaussian_stability_set_paperSharp_of_eta_timeRev` (and its version
for general mean), a bound of the form

`γ(A △ {⟪a, x⟫ ≥ b}) ≤ η + C · ((δ + η) / √(1-ρ))^(1/4)`

for a measurable set `A` whose noise stability is within `δ` of Borell's optimum. This is weaker
than the statement of Mossel–Neeman, *Robust optimality of Gaussian noise stability*: the constant
`C` is chosen after `A`, `ρ`, `δ` and `η`. The time-reversal form is the one that matches the paper.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

/-- For a measurable `A` with `γ(A) = 1/2`, `0 < ρ < 1`, and noise stability at least
`borellJ (1/2) (1/2) ρ - δ`, and for every `η > 0`, there are `C > 0` and a half-space
`{⟪a, x⟫ ≥ b}` with `γ(A △ {⟪a, x⟫ ≥ b}) ≤ η + C · ((δ + η) / √(1-ρ))^(1/4)`. The constant `C`
depends on `A`, `ρ`, `δ` and `η`. -/
theorem robust_gaussian_stability_set_paperSharp_of_eta
    (A : Set (Fin n → ℝ))
    (hA : MeasurableSet A)
    (hμ : gaussianMeasure' n A = 1/2)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ) (hδ : 0 < δ)
    (h_near_opt :
      gaussianNoiseStabilitySet (n := n) A ρ ≥ borellJ (1/2) (1/2) ρ - δ)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧
      ∃ (a : Fin n → ℝ) (b : ℝ),
        gaussianMeasure' n (symmDiff A {x | ∑ i : Fin n, a i * x i ≥ b}) ≤
          η + C * ((δ + η) / (1 - ρ).sqrt) ^ (1/4 : ℝ) := by
  classical
  rcases robust_gaussian_stability_set_paperSharp_of_eta_timeRev (n := n)
      (A := A) (hA := hA) (hμ := hμ)
      (ρ := ρ) (hρ := hρ) (δ := δ) (hδ := hδ)
      (h_near_opt := h_near_opt) (η := η) hη with
    ⟨a, b, ε, _hμB, hTR⟩
  set t : ℝ := -Real.log ρ
  have ht : 0 < t := by
    have hlog_neg : Real.log ρ < 0 :=
      Real.log_neg (by linarith [hρ.1]) (by linarith [hρ.2])
    simpa [t] using (show 0 < -Real.log ρ from by linarith)
  set R : ℝ :=
      8 * max ε ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt ε) with hR_def
  have hR : gaussianMeasure' n (symmDiff A {x | ∑ i : Fin n, a i * x i ≥ b}) ≤ R := by
    simpa [R, hR_def] using hTR
  set X : ℝ := ((δ + η) / (1 - ρ).sqrt) ^ (1 / 4 : ℝ) with hX_def
  have hX_pos : 0 < X := by
    have h1mρ_pos : 0 < (1 - ρ) := sub_pos.2 hρ.2
    have hratio_pos : 0 < (δ + η) / (1 - ρ).sqrt := by
      have : 0 < δ + η := by linarith [hδ, hη]
      have : 0 < (1 - ρ).sqrt := Real.sqrt_pos.2 h1mρ_pos
      positivity
    simpa [X, hX_def] using (Real.rpow_pos_of_pos hratio_pos (1 / 4 : ℝ))
  have hX0 : 0 ≤ X := le_of_lt hX_pos
  have hη0 : 0 ≤ η := le_of_lt hη
  let C : ℝ := R / X + 1
  have hC_pos : 0 < C := by
    have hR0 : 0 ≤ R := by
      rw [hR_def]
      have hbase0 : 0 ≤ Real.exp (2 * t) - 1 := by
        have h2t0 : 0 ≤ 2 * t := by nlinarith [le_of_lt ht]
        exact sub_nonneg.2 (Real.one_le_exp h2t0)
      have hpow0 : 0 ≤ (Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) := by
        exact Real.rpow_nonneg hbase0 _
      have hterm0 : 0 ≤ (Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt ε := by
        exact mul_nonneg hpow0 (Real.sqrt_nonneg _)
      have hmax0 :
          0 ≤ max ε ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt ε) := by
        exact le_trans hterm0 (le_max_right _ _)
      exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hmax0
    have hRX0 : 0 ≤ R / X := div_nonneg hR0 hX0
    dsimp [C]
    linarith
  refine ⟨C, hC_pos, a, b, ?_⟩
  have hCX : C * X = R + X := by
    have hXne : X ≠ 0 := ne_of_gt hX_pos
    dsimp [C]
    calc
      (R / X + 1) * X = (R / X) * X + 1 * X := by ring
      _ = R + X := by simp [div_eq_mul_inv, hXne]
  have hR_le : R ≤ η + C * X := by
    calc
      R ≤ η + (R + X) := by linarith [hη0, hX0]
      _ = η + C * X := by simp [hCX]
  have hmain : gaussianMeasure' n (symmDiff A {x | ∑ i : Fin n, a i * x i ≥ b}) ≤ η + C * X :=
    le_trans hR hR_le
  simpa [X, hX_def] using hmain

/-- The statement of `robust_gaussian_stability_set_paperSharp_of_eta` for sets of Gaussian measure
`μ ∈ (0,1)`, with near-optimality measured against `borellJ μ μ ρ`. The constant `C` depends on
`A`, `ρ`, `δ` and `η`. -/
theorem robust_gaussian_stability_set_paperSharp_of_eta_of_mean
    (A : Set (Fin n → ℝ))
    (hA : MeasurableSet A)
    {μ : ℝ}
    (hμIoo : μ ∈ Set.Ioo (0 : ℝ) 1)
    (hμ : gaussianMeasure' n A = μ)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ) (hδ : 0 < δ)
    (h_near_opt :
      gaussianNoiseStabilitySet (n := n) A ρ ≥ borellJ μ μ ρ - δ)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧
      ∃ (a : Fin n → ℝ) (b : ℝ),
        gaussianMeasure' n (symmDiff A {x | ∑ i : Fin n, a i * x i ≥ b}) ≤
          η + C * ((δ + η) / (1 - ρ).sqrt) ^ (1/4 : ℝ) := by
  classical
  rcases robust_gaussian_stability_set_paperSharp_of_eta_timeRev_of_mean (n := n)
      (μ := μ) (hμIoo := hμIoo) (A := A) (hA := hA) (hμ := hμ)
      (ρ := ρ) (hρ := hρ) (δ := δ) (hδ := hδ)
      (h_near_opt := h_near_opt) (η := η) hη with
    ⟨a, b, ε, _hμB, hTR⟩
  set t : ℝ := -Real.log ρ
  have ht : 0 < t := by
    have hlog_neg : Real.log ρ < 0 :=
      Real.log_neg (by linarith [hρ.1]) (by linarith [hρ.2])
    simpa [t] using (show 0 < -Real.log ρ from by linarith)
  set R : ℝ :=
      8 * max ε ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt ε) with hR_def
  have hR : gaussianMeasure' n (symmDiff A {x | ∑ i : Fin n, a i * x i ≥ b}) ≤ R := by
    simpa [R, hR_def] using hTR
  set X : ℝ := ((δ + η) / (1 - ρ).sqrt) ^ (1 / 4 : ℝ) with hX_def
  have hX_pos : 0 < X := by
    have h1mρ_pos : 0 < (1 - ρ) := sub_pos.2 hρ.2
    have hratio_pos : 0 < (δ + η) / (1 - ρ).sqrt := by
      have : 0 < δ + η := by linarith [hδ, hη]
      have : 0 < (1 - ρ).sqrt := Real.sqrt_pos.2 h1mρ_pos
      positivity
    simpa [X, hX_def] using (Real.rpow_pos_of_pos hratio_pos (1 / 4 : ℝ))
  have hX0 : 0 ≤ X := le_of_lt hX_pos
  have hη0 : 0 ≤ η := le_of_lt hη
  let C : ℝ := R / X + 1
  have hC_pos : 0 < C := by
    have hR0 : 0 ≤ R := by
      rw [hR_def]
      have hbase0 : 0 ≤ Real.exp (2 * t) - 1 := by
        have h2t0 : 0 ≤ 2 * t := by nlinarith [le_of_lt ht]
        exact sub_nonneg.2 (Real.one_le_exp h2t0)
      have hpow0 : 0 ≤ (Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) := by
        exact Real.rpow_nonneg hbase0 _
      have hterm0 : 0 ≤ (Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt ε := by
        exact mul_nonneg hpow0 (Real.sqrt_nonneg _)
      have hmax0 :
          0 ≤ max ε ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt ε) := by
        exact le_trans hterm0 (le_max_right _ _)
      exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hmax0
    have hRX0 : 0 ≤ R / X := div_nonneg hR0 hX0
    dsimp [C]
    linarith
  refine ⟨C, hC_pos, a, b, ?_⟩
  have hCX : C * X = R + X := by
    have hXne : X ≠ 0 := ne_of_gt hX_pos
    dsimp [C]
    calc
      (R / X + 1) * X = (R / X) * X + 1 * X := by ring
      _ = R + X := by simp [div_eq_mul_inv, hXne]
  have hR_le : R ≤ η + C * X := by
    calc
      R ≤ η + (R + X) := by linarith [hη0, hX0]
      _ = η + C * X := by simp [hCX]
  have hmain : gaussianMeasure' n (symmDiff A {x | ∑ i : Fin n, a i * x i ≥ b}) ≤ η + C * X :=
    le_trans hR hR_le
  simpa [X, hX_def] using hmain

end

end Gaussian.RobustBorell
