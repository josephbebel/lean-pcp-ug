import Boolean.Fourier.Basic
import Mathlib.Tactic

/-!
# Noise stability forces low-degree mass

If `0 ≤ ρ < 1` and `Stab_ρ(f) ≥ (1-ε)‖f‖₂²`, then for every degree `d`
  `∑_{|S|>d} f̂(S)² ≤ ε/(1-ρ^{d+1}) · ‖f‖₂²`
(`noise_stability_forces_low_degree_mass`), and equivalently the mass on degrees `≤ d` is at
least `(1 - ε/(1-ρ^{d+1}))‖f‖₂²` (`low_degree_mass_bound`).

The proof is algebraic:
  `‖f‖₂² - Stab_ρ(f) = ∑_S (1-ρ^|S|) f̂(S)² ≥ (1-ρ^{d+1}) ∑_{|S|>d} f̂(S)²`,
where the last inequality uses `ρ^t ≤ ρ^{d+1}` for `t > d` when `0 ≤ ρ < 1`.
-/

namespace Boolean.Cube

open scoped BigOperators
open Classical Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Splitting Parseval and Noise Stability by Degree -/

/-- Parseval identity split by a degree threshold:
    `⟪f, f⟫ = (low-degree terms) + (high-degree terms)`. -/
lemma parseval_split (f : Ω ι → ℝ) (d : ℕ) :
    ip f f = (∑ S ∈ univ.filter (fun S => S.card ≤ d), (fhat f S)^2) +
             (∑ S ∈ univ.filter (fun S => d < S.card), (fhat f S)^2) := by
  have h := parseval_coeffs f
  rw [← h]
  have heq : univ.filter (fun S : Finset ι => ¬S.card ≤ d) =
             univ.filter (fun S : Finset ι => d < S.card) := by
    ext S
    simp only [mem_filter, mem_univ, true_and]
    omega
  rw [← Finset.sum_filter_add_sum_filter_not (s := univ) (p := fun S => S.card ≤ d)]
  congr 1
  rw [heq]

/-- Noise stability split by a degree threshold:
    `Stab_ρ(f) = (low-degree terms) + (high-degree terms)`. -/
lemma noiseStability_split (f : Ω ι → ℝ) (ρ : ℝ) (d : ℕ) :
    noiseStability ρ f =
      (∑ S ∈ univ.filter (fun S => S.card ≤ d), ρ^S.card * (fhat f S)^2) +
      (∑ S ∈ univ.filter (fun S => d < S.card), ρ^S.card * (fhat f S)^2) := by
  unfold noiseStability
  have heq : univ.filter (fun S : Finset ι => ¬S.card ≤ d) =
             univ.filter (fun S : Finset ι => d < S.card) := by
    ext S
    simp only [mem_filter, mem_univ, true_and]
    omega
  rw [← Finset.sum_filter_add_sum_filter_not (s := univ) (p := fun S => S.card ≤ d)]
  congr 1
  rw [heq]

/-! ### The Stability Gap -/

/-- The stability gap: `gap_ρ(f) := ⟪f,f⟫ - Stab_ρ(f) = ∑_S (1-ρ^|S|)(f̂(S))²`. -/
noncomputable def stabilityGap (ρ : ℝ) (f : Ω ι → ℝ) : ℝ :=
  ip f f - noiseStability ρ f

/-- The stability gap equals the weighted sum of squared Fourier coefficients. -/
lemma stabilityGap_eq_sum (f : Ω ι → ℝ) (ρ : ℝ) :
    stabilityGap ρ f = ∑ S : Finset ι, (1 - ρ^S.card) * (fhat f S)^2 := by
  unfold stabilityGap noiseStability
  rw [← parseval_coeffs f]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro S _
  ring

/-- For `0 ≤ ρ ≤ 1` and `m ≤ n`, `ρ^n ≤ ρ^m`. -/
lemma pow_le_pow_of_le_one_nat {ρ : ℝ} (hρ_nonneg : 0 ≤ ρ) (hρ_le : ρ ≤ 1)
    {m n : ℕ} (hmn : m ≤ n) : ρ^n ≤ ρ^m :=
  pow_le_pow_of_le_one hρ_nonneg hρ_le hmn

/-- For `0 ≤ ρ ≤ 1` and `m ≤ n`, `1 - ρ^m ≤ 1 - ρ^n`. -/
lemma one_sub_pow_antimono {ρ : ℝ} (hρ_nonneg : 0 ≤ ρ) (hρ_le : ρ ≤ 1)
    {m n : ℕ} (hmn : m ≤ n) : 1 - ρ^m ≤ 1 - ρ^n := by
  have h := pow_le_pow_of_le_one_nat hρ_nonneg hρ_le hmn
  linarith

/-- For `0 ≤ ρ < 1` and `t > d`, `1 - ρ^{d+1} ≤ 1 - ρ^t`. -/
lemma one_sub_pow_ge_of_card_gt {ρ : ℝ} (hρ_nonneg : 0 ≤ ρ) (hρ_lt : ρ < 1)
    {t d : ℕ} (ht : d < t) : 1 - ρ^(d+1) ≤ 1 - ρ^t := by
  have h : d + 1 ≤ t := ht
  exact one_sub_pow_antimono hρ_nonneg hρ_lt.le h

/-- For `0 ≤ ρ < 1`, the stability gap is at least `(1 - ρ^{d+1})` times the Fourier mass on
degrees `> d`. -/
lemma gap_ge_tail_weighted (f : Ω ι → ℝ) (ρ : ℝ) (d : ℕ)
    (hρ_nonneg : 0 ≤ ρ) (hρ_lt : ρ < 1) :
    stabilityGap ρ f ≥
      (1 - ρ^(d+1)) * ∑ S ∈ univ.filter (fun S => d < S.card), (fhat f S)^2 := by
  rw [stabilityGap_eq_sum]
  -- Split the sum into low and high degree parts
  have heq : univ.filter (fun S : Finset ι => ¬S.card ≤ d) =
             univ.filter (fun S : Finset ι => d < S.card) := by
    ext S
    simp only [mem_filter, mem_univ, true_and]
    omega
  have hsplit : ∑ S : Finset ι, (1 - ρ^S.card) * (fhat f S)^2 =
      (∑ S ∈ univ.filter (fun S => S.card ≤ d), (1 - ρ^S.card) * (fhat f S)^2) +
      (∑ S ∈ univ.filter (fun S => d < S.card), (1 - ρ^S.card) * (fhat f S)^2) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := univ) (p := fun S => S.card ≤ d)]
    congr 1
    rw [heq]
  rw [hsplit]
  -- The low-degree part is non-negative
  have hlow_nonneg : 0 ≤ ∑ S ∈ univ.filter (fun S => S.card ≤ d), (1 - ρ^S.card) * (fhat f S)^2 := by
    apply Finset.sum_nonneg
    intro S hS
    apply mul_nonneg
    · have hpow : ρ^S.card ≤ 1 := by
        apply pow_le_one₀ hρ_nonneg hρ_lt.le
      linarith
    · exact sq_nonneg _
  -- The high-degree part is ≥ (1 - ρ^{d+1}) * tail
  have hhigh_ge : (∑ S ∈ univ.filter (fun S => d < S.card), (1 - ρ^S.card) * (fhat f S)^2) ≥
      (1 - ρ^(d+1)) * ∑ S ∈ univ.filter (fun S => d < S.card), (fhat f S)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact one_sub_pow_ge_of_card_gt hρ_nonneg hρ_lt hS
  linarith

/-! ### Main Theorem -/

/-- **Noise stability forces low-degree mass.** If `0 ≤ ρ < 1`, `0 ≤ ε`,
`1 - ρ^{d+1} > 0` and `Stab_ρ(f) ≥ (1-ε)⟪f,f⟫`, then the Fourier mass on degrees `> d`,
`∑_{|S|>d} f̂(S)²`, is at most `ε/(1-ρ^{d+1}) · ⟪f,f⟫`. -/
theorem noise_stability_forces_low_degree_mass (f : Ω ι → ℝ) (ρ ε : ℝ) (d : ℕ)
    (hρ_nonneg : 0 ≤ ρ) (hρ_lt : ρ < 1)
    (_hε_nonneg : 0 ≤ ε)
    (h_stab : noiseStability ρ f ≥ (1 - ε) * ip f f)
    (h_denom : 1 - ρ^(d+1) > 0) :
    ∑ S ∈ univ.filter (fun S => d < S.card), (fhat f S)^2 ≤
      ε / (1 - ρ^(d+1)) * ip f f := by
  -- Step 1: Upper bound on the stability gap from the hypothesis
  have h_gap_upper : stabilityGap ρ f ≤ ε * ip f f := by
    unfold stabilityGap
    linarith
  -- Step 2: Lower bound on the stability gap from gap_ge_tail_weighted
  have h_gap_lower := gap_ge_tail_weighted f ρ d hρ_nonneg hρ_lt
  -- Step 3: Combine the bounds
  have h_combined : (1 - ρ^(d+1)) * ∑ S ∈ univ.filter (fun S => d < S.card), (fhat f S)^2 ≤
      ε * ip f f := by
    linarith
  -- Step 4: Divide by (1 - ρ^{d+1})
  have h_denom_pos : 0 < 1 - ρ^(d+1) := h_denom
  calc ∑ S ∈ univ.filter (fun S => d < S.card), (fhat f S)^2
      = (1 - ρ^(d+1))⁻¹ * ((1 - ρ^(d+1)) * ∑ S ∈ univ.filter (fun S => d < S.card), (fhat f S)^2) := by
        field_simp
    _ ≤ (1 - ρ^(d+1))⁻¹ * (ε * ip f f) := by
        apply mul_le_mul_of_nonneg_left h_combined
        exact le_of_lt (inv_pos.mpr h_denom_pos)
    _ = ε / (1 - ρ^(d+1)) * ip f f := by
        rw [inv_eq_one_div]
        ring

/-- **Low-degree mass bound.** Under the hypotheses of
`noise_stability_forces_low_degree_mass`, the Fourier mass on degrees `≤ d`,
`∑_{|S|≤d} f̂(S)²`, is at least `(1 - ε/(1-ρ^{d+1})) · ⟪f,f⟫`. -/
theorem low_degree_mass_bound (f : Ω ι → ℝ) (ρ ε : ℝ) (d : ℕ)
    (hρ_nonneg : 0 ≤ ρ) (hρ_lt : ρ < 1)
    (hε_nonneg : 0 ≤ ε)
    (h_stab : noiseStability ρ f ≥ (1 - ε) * ip f f)
    (h_denom : 1 - ρ^(d+1) > 0) :
    ∑ S ∈ univ.filter (fun S => S.card ≤ d), (fhat f S)^2 ≥
      (1 - ε / (1 - ρ^(d+1))) * ip f f := by
  have h_tail := noise_stability_forces_low_degree_mass f ρ ε d hρ_nonneg hρ_lt hε_nonneg h_stab h_denom
  have h_parseval := parseval_split f d
  have h_low : ∑ S ∈ univ.filter (fun S => S.card ≤ d), (fhat f S)^2 =
      ip f f - ∑ S ∈ univ.filter (fun S => d < S.card), (fhat f S)^2 := by
    linarith
  rw [h_low]
  have h_denom_pos : 0 < 1 - ρ^(d+1) := h_denom
  linarith

end Boolean.Cube
