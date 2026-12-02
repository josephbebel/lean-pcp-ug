import Gaussian.RobustBorell.Route2.Entry.Paper
import Gaussian.Measure.Basic
import Gaussian.RobustBorell.Route2.Entry.Basic
import Gaussian.RobustBorell.Route2.Entry.ChangeRho
import Gaussian.RobustBorell.Route2.Entry.RegularizedChangeRho
import Gaussian.Borell.StabilityBound

/-!
# Robust Borell noise stability: one-function endpoints

This file states the one-function robust form of Borell's noise stability inequality
(Theorem 1.5 of Mossel–Neeman, *Robust optimality of Gaussian noise stability*): a
`[0,1]`-valued function on Gaussian space whose noise stability is within `δ` of the optimum is
close in `L¹` to an affine-CDF function `x ↦ Φ(⟪a, x⟫ - b)` (`cdfAffine a b`).

The proofs go through the epigraph argument: the robust theorem for sets is applied to the
epigraph of `f` in `ℝⁿ⁺¹`, and the resulting near-halfspace is converted back into a
`cdfAffine` function (the modules under `Gaussian.RobustBorell.Route2`). The file also proves
Sheppard's formula and the identity between the optimal correlation `1/4 + arcsin(ρ)/(2π)` and
`borellJ (1/2) (1/2) ρ`.

## Main results

* `robust_gaussian_stability_1_func`: arbitrary mean, no interior hypothesis.
* `robust_gaussian_stability_1_func_half`: the centered case with the `1/4` exponent.
* `robust_gaussian_stability_1_func_sub_eps`: the `1/4 - ε` exponent of the paper, with
  explicit smallness conditions.
* `robust_gaussian_stability_1_func_of_mean`,
  `robust_gaussian_stability_1_func_of_fixed_eps_of_mean`: arbitrary mean, under an interior
  hypothesis or with an explicit regularization scale.
* the `..._change_rho_explicit...` theorems: centered forms with the explicit threshold
  `cos(ε/2) < ρ` from the change of correlation (Proposition 6.8 of the paper).

## Implementation notes

In all of these statements the constants (`C`, and `ε0` where it appears) are existentially
quantified after `f`, `ρ` and `δ`, so they may depend on `f`. The paper's constant `C(ε)`
depends only on `ε`. Where `C` enters a smallness hypothesis, a large `C` makes the hypothesis
fail; where there is no smallness hypothesis, a large `C` makes the bound exceed the trivial
bound `1`. The statements are therefore weaker than the paper's theorem.
-/

open Finset

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory Asymptotics

variable {n r : ℕ}

open Classical

/-! ### Sheppard's formula and the optimal correlation -/

/-- **Sheppard's formula**: for a standard bivariate Gaussian `(Z₁, Z₂)` with correlation
`ρ ∈ (-1, 1)`, `P(Z₁ ≤ 0, Z₂ ≤ 0) = 1/4 + arcsin(ρ)/(2π)`.

Proof outline:
1. By symmetry under negation, `P(Z₁ ≤ 0, Z₂ ≤ 0) = P(Z₁ ≥ 0, Z₂ ≥ 0)`.
2. By the orthant formula, `P(Z₁ > 0, Z₂ < 0) = arccos(ρ)/(2π)`.
3. The first marginal gives `P(Z₁ ≥ 0) = 1/2`, and the line `Z₁ = 0` is null, so
   `P(Z₁ ≥ 0, Z₂ ≥ 0) = 1/2 - arccos(ρ)/(2π)`.
4. `arccos(ρ) = π/2 - arcsin(ρ)` gives `1/4 + arcsin(ρ)/(2π)`.
-/
lemma bivariateGaussian_lower_left_quadrant (ρ : ℝ) (hρ : -1 < ρ ∧ ρ < 1) :
    (bivariateGaussian ρ).real (Set.Iic 0 ×ˢ Set.Iic 0) =
      1/4 + Real.arcsin ρ / (2 * Real.pi) := by
  -- By symmetry, P(Z₁ ≤ 0, Z₂ ≤ 0) = P(Z₁ ≥ 0, Z₂ ≥ 0)
  have h_symm : (bivariateGaussian ρ).real (Set.Iic (0:ℝ) ×ˢ Set.Iic (0:ℝ)) =
      (bivariateGaussian ρ).real (Set.Ici (0:ℝ) ×ˢ Set.Ici (0:ℝ)) := by
    have h := bivariateGaussian_Ici_eq_Iic ρ 0
    simp only [neg_zero] at h
    exact h.symm
  rw [h_symm]

  -- P(Z₁ > 0, Z₂ < 0) = arccos(ρ)/(2π) by the orthant formula
  have h_orthant := bivariate_gaussian_orthant_prob ρ hρ

  -- arccos(ρ) = π/2 - arcsin(ρ)
  have h_arccos : Real.arccos ρ = Real.pi / 2 - Real.arcsin ρ :=
    Real.arccos_eq_pi_div_two_sub_arcsin ρ

  -- P(Z₁ ≥ 0) = 1/2: the first marginal is `gaussianReal 0 1`, which is symmetric
  have h_marginal : (bivariateGaussian ρ) (Set.Ici (0:ℝ) ×ˢ (Set.univ : Set ℝ)) = 1/2 := by
    have h_preimage : Prod.fst ⁻¹' (Set.Ici (0:ℝ)) = Set.Ici (0:ℝ) ×ˢ (Set.univ : Set ℝ) := by
      ext ⟨x, y⟩
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ici, Set.mem_univ, and_true]
    rw [← h_preimage]
    have h_fst_eq : (bivariateGaussian ρ) (Prod.fst ⁻¹' Set.Ici 0) =
        (bivariateGaussian ρ).map Prod.fst (Set.Ici 0) := by
      rw [MeasureTheory.Measure.map_apply measurable_fst measurableSet_Ici]
    rw [h_fst_eq]
    -- (bivariateGaussian ρ).map Prod.fst = (bivariateGaussian ρ).fst = gaussianReal 0 1
    have h_fst_marginal := bivariateGaussian_fst_marginal (ρ := ρ)
    rw [MeasureTheory.Measure.fst] at h_fst_marginal
    rw [h_fst_marginal]
    -- `Ici 0` and `Ioi 0` differ by a null set
    have h_noatoms : MeasureTheory.NullSingletonClass (ProbabilityTheory.gaussianReal 0 1) :=
      ProbabilityTheory.nullSingletonClass_gaussianReal (one_ne_zero : (1 : NNReal) ≠ 0)
    have h_Ici_eq_Ioi : (ProbabilityTheory.gaussianReal 0 1) (Set.Ici (0:ℝ)) =
        (ProbabilityTheory.gaussianReal 0 1) (Set.Ioi (0:ℝ)) :=
      MeasureTheory.measure_congr MeasureTheory.Ioi_ae_eq_Ici.symm
    -- (gaussianReal 0 1) (Set.Ioi 0) = 1 - stdNormalCDF 0 = 1 - 1/2 = 1/2
    have h_Ioi : (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioi (0:ℝ)) = 1 - stdNormalCDF 0 :=
      stdNormalCDF_Ioi 0
    rw [stdNormalCDF_zero] at h_Ioi
    have h_fin : (ProbabilityTheory.gaussianReal 0 1) (Set.Ioi 0) ≠ ⊤ :=
      MeasureTheory.measure_ne_top _ _
    have h_Ioi_ennreal : (ProbabilityTheory.gaussianReal 0 1) (Set.Ioi (0:ℝ)) = 1/2 := by
      rw [← ENNReal.ofReal_toReal h_fin]
      rw [MeasureTheory.Measure.real] at h_Ioi
      rw [h_Ioi]
      have : (1 : ℝ) - 1/2 = 1/2 := by norm_num
      rw [this]
      simp only [one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 2)]
      norm_num
    rw [h_Ici_eq_Ioi, h_Ioi_ennreal]

  -- Split Ici 0 ×ˢ univ = (Ici 0 ×ˢ Ici 0) ∪ (Ici 0 ×ˢ Iio 0)
  have h_split_union : Set.Ici (0:ℝ) ×ˢ (Set.univ : Set ℝ) =
      (Set.Ici (0:ℝ) ×ˢ Set.Ici (0:ℝ)) ∪ (Set.Ici (0:ℝ) ×ˢ Set.Iio (0:ℝ)) := by
    ext ⟨x, y⟩
    simp only [Set.mem_prod, Set.mem_univ, and_true, Set.mem_union, Set.mem_Ici, Set.mem_Iio]
    constructor
    · intro hx
      by_cases hy : 0 ≤ y
      · left; exact ⟨hx, hy⟩
      · right; exact ⟨hx, not_le.mp hy⟩
    · intro h
      rcases h with ⟨hx, _⟩ | ⟨hx, _⟩ <;> exact hx

  have h_disjoint :
      Disjoint (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) (Set.Ici (0 : ℝ) ×ˢ Set.Iio (0 : ℝ)) := by
    refine (Set.disjoint_left).2 ?_
    intro p hp hp'
    rcases (by simpa [Set.mem_prod, Set.mem_Ici] using hp) with ⟨_hx, hy1⟩
    rcases (by simpa [Set.mem_prod, Set.mem_Ici, Set.mem_Iio] using hp') with ⟨_hx', hy2⟩
    exact (not_lt_of_ge hy1) hy2

  -- P(Z₁ ≥ 0, Z₂ < 0) = P(Z₁ > 0, Z₂ < 0), since {0} ×ˢ Iio 0 is null
  have h_Ici_Iio_eq_Ioi_Iio : (bivariateGaussian ρ) (Set.Ici (0:ℝ) ×ˢ Set.Iio (0:ℝ)) =
      (bivariateGaussian ρ) (Set.Ioi (0:ℝ) ×ˢ Set.Iio (0:ℝ)) := by
    have h_subset : Set.Ioi (0:ℝ) ×ˢ Set.Iio (0:ℝ) ⊆ Set.Ici (0:ℝ) ×ˢ Set.Iio (0:ℝ) := by
      intro ⟨x, y⟩ ⟨hx, hy⟩
      simp only [Set.mem_Ioi] at hx
      simp only [Set.mem_prod, Set.mem_Ici, Set.mem_Iio]
      exact ⟨le_of_lt hx, hy⟩
    -- {0} ×ˢ Iio 0 has measure 0 since first marginal gives singleton measure 0
    have h_null_strip : (bivariateGaussian ρ) ({(0:ℝ)} ×ˢ (Set.univ : Set ℝ)) = 0 := by
      have h_eq : {(0:ℝ)} ×ˢ (Set.univ : Set ℝ) = Prod.fst ⁻¹' {0} := by
        ext ⟨x, y⟩; simp
      rw [h_eq]
      have h_map_eq : (bivariateGaussian ρ) (Prod.fst ⁻¹' {0}) =
          (bivariateGaussian ρ).map Prod.fst {0} := by
        rw [MeasureTheory.Measure.map_apply measurable_fst (measurableSet_singleton _)]
      rw [h_map_eq]
      -- (bivariateGaussian ρ).map Prod.fst = (bivariateGaussian ρ).fst = gaussianReal 0 1
      have h_fst := bivariateGaussian_fst_marginal (ρ := ρ)
      rw [MeasureTheory.Measure.fst] at h_fst
      rw [h_fst]
      exact gaussianReal_std_measure_singleton 0
    have h_null : (bivariateGaussian ρ) ({(0:ℝ)} ×ˢ Set.Iio (0:ℝ)) = 0 := by
      apply le_antisymm
      · calc (bivariateGaussian ρ) ({0} ×ˢ Set.Iio 0)
            ≤ (bivariateGaussian ρ) ({0} ×ˢ Set.univ) :=
              MeasureTheory.measure_mono (Set.prod_mono (le_refl _) (Set.subset_univ _))
          _ = 0 := h_null_strip
      · exact zero_le
    -- The difference Ici \ Ioi = {0}
    have h_diff : Set.Ici (0:ℝ) ×ˢ Set.Iio (0:ℝ) \ Set.Ioi (0:ℝ) ×ˢ Set.Iio (0:ℝ) =
        {0} ×ˢ Set.Iio (0:ℝ) := by
      ext ⟨x, y⟩
      simp only [Set.mem_sdiff, Set.mem_prod, Set.mem_Ici, Set.mem_Iio,
        Set.mem_Ioi, Set.mem_singleton_iff]
      constructor
      · intro ⟨⟨hx_ge, hy⟩, h_not⟩
        -- since y < 0, ¬(0 < x ∧ y < 0) forces x ≤ 0
        have hx_le : x ≤ 0 := by
          by_contra hx_pos
          push Not at hx_pos
          exact h_not ⟨hx_pos, hy⟩
        exact ⟨le_antisymm hx_le hx_ge, hy⟩
      · intro ⟨hx_eq, hy⟩
        refine ⟨⟨le_of_eq hx_eq.symm, hy⟩, ?_⟩
        intro ⟨hx_pos, _⟩
        rw [hx_eq] at hx_pos
        exact lt_irrefl 0 hx_pos
    apply le_antisymm
    · have h_union : Set.Ici (0:ℝ) ×ˢ Set.Iio (0:ℝ) =
          Set.Ioi (0:ℝ) ×ˢ Set.Iio (0:ℝ) ∪ {0} ×ˢ Set.Iio (0:ℝ) := by
        rw [← h_diff]
        ext ⟨x, y⟩
        simp only [Set.mem_sdiff, Set.mem_union]
        constructor
        · intro hxy
          by_cases h : (x, y) ∈ Set.Ioi 0 ×ˢ Set.Iio 0
          · left; exact h
          · right; exact ⟨hxy, h⟩
        · intro h
          rcases h with h1 | ⟨h1, _⟩
          · exact h_subset h1
          · exact h1
      rw [h_union]
      calc (bivariateGaussian ρ) (Set.Ioi 0 ×ˢ Set.Iio 0 ∪ {0} ×ˢ Set.Iio 0)
          ≤ (bivariateGaussian ρ) (Set.Ioi 0 ×ˢ Set.Iio 0) +
              (bivariateGaussian ρ) ({0} ×ˢ Set.Iio 0) := MeasureTheory.measure_union_le _ _
        _ = (bivariateGaussian ρ) (Set.Ioi 0 ×ˢ Set.Iio 0) := by simp [h_null]
    · exact MeasureTheory.measure_mono h_subset

  -- P(Ici × Ici) + P(Ici × Iio) = P(Z₁ ≥ 0)
  have h_measure_split : (bivariateGaussian ρ) (Set.Ici (0:ℝ) ×ˢ Set.Ici (0:ℝ)) +
      (bivariateGaussian ρ) (Set.Ici (0:ℝ) ×ˢ Set.Iio (0:ℝ)) =
      (bivariateGaussian ρ) (Set.Ici (0:ℝ) ×ˢ (Set.univ : Set ℝ)) := by
    rw [h_split_union]
    rw [MeasureTheory.measure_union h_disjoint]
    exact MeasurableSet.prod measurableSet_Ici measurableSet_Iio

  -- P(Ici × Ici) + arccos(ρ)/(2π) = 1/2, so
  -- P(Ici × Ici) = 1/2 - arccos(ρ)/(2π) = 1/2 - (π/2 - arcsin(ρ))/(2π) = 1/4 + arcsin(ρ)/(2π)
  have h_crossing : ((bivariateGaussian ρ) (Set.Ioi (0:ℝ) ×ˢ Set.Iio (0:ℝ))).toReal =
      Real.arccos ρ / (2 * Real.pi) := h_orthant

  rw [MeasureTheory.Measure.real]
  have h_key : (bivariateGaussian ρ) (Set.Ici 0 ×ˢ Set.Ici 0) +
      (bivariateGaussian ρ) (Set.Ioi 0 ×ˢ Set.Iio 0) = 1/2 := by
    calc (bivariateGaussian ρ) (Set.Ici 0 ×ˢ Set.Ici 0) +
          (bivariateGaussian ρ) (Set.Ioi 0 ×ˢ Set.Iio 0)
        = (bivariateGaussian ρ) (Set.Ici 0 ×ˢ Set.Ici 0) +
            (bivariateGaussian ρ) (Set.Ici 0 ×ˢ Set.Iio 0) := by rw [← h_Ici_Iio_eq_Ioi_Iio]
      _ = (bivariateGaussian ρ) (Set.Ici 0 ×ˢ Set.univ) := h_measure_split
      _ = 1/2 := h_marginal

  have h_ne_top1 : (bivariateGaussian ρ) (Set.Ici 0 ×ˢ Set.Ici 0) ≠ ⊤ :=
    MeasureTheory.measure_ne_top _ _
  have h_ne_top2 : (bivariateGaussian ρ) (Set.Ioi 0 ×ˢ Set.Iio 0) ≠ ⊤ :=
    MeasureTheory.measure_ne_top _ _
  have h_half_ne_top : (1/2 : ENNReal) ≠ ⊤ := by norm_num
  have h_key_real : ((bivariateGaussian ρ) (Set.Ici 0 ×ˢ Set.Ici 0)).toReal +
      ((bivariateGaussian ρ) (Set.Ioi 0 ×ˢ Set.Iio 0)).toReal = 1/2 := by
    rw [← ENNReal.toReal_add h_ne_top1 h_ne_top2, h_key]
    norm_num
  rw [h_crossing] at h_key_real
  have h_result : ((bivariateGaussian ρ) (Set.Ici 0 ×ˢ Set.Ici 0)).toReal =
      1/2 - Real.arccos ρ / (2 * Real.pi) := by linarith
  rw [h_result, h_arccos]
  ring_nf
  field_simp
  ring

/-- The optimal Gaussian correlation `1/4 + arcsin(ρ)/(2π)` equals `borellJ (1/2) (1/2) ρ`
for `0 < ρ < 1`. This identifies the correlation form of Borell's inequality for mean-`1/2`
functions with its `J`-functional form. The proof uses Sheppard's formula
(`bivariateGaussian_lower_left_quadrant`) and `stdNormalQuantile (1/2) = 0`. -/
lemma optimalGaussianCorrelation_eq_borellJ (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) :
    optimalGaussianCorrelation' ρ = borellJ (1/2) (1/2) ρ := by
  -- borellJ (1/2) (1/2) ρ = P(Z₁ ≤ stdNormalQuantile 0.5, Z₂ ≤ stdNormalQuantile 0.5)
  --                   = P(Z₁ ≤ 0, Z₂ ≤ 0)  [since stdNormalQuantile 0.5 = 0]
  --                   = 1/4 + arcsin(ρ)/(2π)  [by Sheppard]
  --                   = optimalGaussianCorrelation' ρ
  have hρ' : -1 < ρ ∧ ρ < 1 := ⟨by linarith, hρ.2⟩
  have h_quant : stdNormalQuantile (1/2) = 0 := stdNormalQuantile_half
  have h_05_eq : (0.5 : ℝ) = 1/2 := by norm_num
  unfold optimalGaussianCorrelation' borellJ
  simp only [show ((1:ℝ)/2) ≤ 0 ↔ False by norm_num,
    show ((1:ℝ)/2) ≥ 1 ↔ False by norm_num, false_or, false_and, ite_false, h_quant]
  rw [bivariateGaussian_lower_left_quadrant ρ hρ']
  ring

/--
**Centered robust Borell theorem with exponent `1/4`** (Theorem 1.5 of Mossel–Neeman, case
`𝔼f = 1/2`).

Let `f : ℝⁿ → [0,1]` be measurable with mean `1/2`, let `0 < ρ < 1`, `δ > 0`, and suppose
`J_ρ(f, f) ≥ borellJ (1/2) (1/2) ρ - δ`. Then there is `C > 0` such that, if `δ ≤ 1`, there is
`ε0 > 0` for which the two smallness conditions `2δ ≤ ε0/4` and
`2δ ≤ (ε0/(4C))⁴ · √(1-ρ) / 2` imply
`‖f - Φ(⟪a, ·⟫ - b)‖_{L¹} ≤ δ + (1 + C · 2^{1/4}) · (2δ/√(1-ρ))^{1/4}` for some `a`, `b`.

The paper states: for every `ε > 0` there are `ρ₀ < 1` and `C(ε)` such that for `ρ₀ < ρ < 1`
and `f : ℝⁿ → [0,1]` with `𝔼f = 1/2`,
`𝔼|f(X) - Φ(⟪a, X⟫)| ≤ C(ε) (δ(f,f)/√(1-ρ))^{1/4 - ε}` for some `a`.

Since `C` is chosen after `f` and occurs in the smallness conditions, a large `C` makes them
fail, so this statement is weaker than the paper's, where `C(ε)` depends only on `ε`.

The paper's proof (its Section 6) reduces the correlation (Proposition 6.8), approximates
`P_t f` by an affine-CDF function (Proposition 6.1, via the reverse-Hölder bound of
Proposition 6.2), and transfers the conclusion from `P_t f` back to `f` by time reversal
(Propositions 5.1 and 5.3). The formal
proof applies the regularized epigraph theorem
`OneFunc.robust_gaussian_stability_1_func_route2_paperSharp_regularized_entry`.
-/
theorem robust_gaussian_stability_1_func_half
    (n : ℕ) (f : GaussianSpace n → ℝ)
    (hf_meas : Measurable f)
    (h_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (h_mean : gaussianMean n f = (1/2 : ℝ))
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ) (hδ : 0 < δ)
    (h_near_opt : gaussianNoiseStabilityJ' n ρ f f ≥ borellJ (1/2) (1/2) ρ - δ) :
    ∃ (C : ℝ), 0 < C ∧
      (δ ≤ 1 →
        ∃ ε0 : ℝ, 0 < ε0 ∧
          (2 * δ ≤ ε0 / 4 →
            2 * δ ≤ ((ε0 / (4 * C)) ^ (4 : ℕ)) * (1 - ρ).sqrt / 2 →
              ∃ (a : Fin n → ℝ) (b : ℝ),
                gaussianL1Distance' n f (cdfAffine (n := n) a b) ≤
                  δ +
                    (1 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) *
                      ((2 * δ) / (1 - ρ).sqrt) ^ (1 / 4 : ℝ))) := by
  simpa using
    (Gaussian.RobustBorell.OneFunc.robust_gaussian_stability_1_func_route2_paperSharp_regularized_entry
      (n := n) (f := f) (hf_meas := hf_meas) (hf_range := h_range) (h_mean := h_mean)
      (ρ := ρ) (hρ := hρ) (δ := δ) (hδ := hδ) (h_near_opt := h_near_opt))

/--
Arbitrary-mean robust Borell theorem under a uniform-interior hypothesis. If `f` takes values
in `[ε0, 1 - ε0]`, has mean `μ ∈ (0,1)`, and `J_ρ(f, f) ≥ borellJ μ μ ρ - δ`, then there is
`C > 0` such that `δ ≤ ε0/4`, `δ ≤ 1` and `δ ≤ (ε0/(4C))⁴ · √(1-ρ) / 2` together imply
`‖f - cdfAffine a b‖_{L¹} ≤ (1 + C · 2^{1/4}) · (δ/√(1-ρ))^{1/4}` for some `a`, `b`.

`robust_gaussian_stability_1_func` removes the interior hypothesis.
-/
theorem robust_gaussian_stability_1_func_of_mean
    (n : ℕ) (ε0 : ℝ) (hε0 : 0 < ε0)
    (f : GaussianSpace n → ℝ)
    (hf_meas : Measurable f)
    (hf_interior : ∀ x, ε0 ≤ f x ∧ f x ≤ 1 - ε0)
    {μ : ℝ}
    (hμIoo : μ ∈ Set.Ioo (0 : ℝ) 1)
    (h_mean : gaussianMean n f = μ)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ) (hδ : 0 < δ)
    (h_near_opt : gaussianNoiseStabilityJ' n ρ f f ≥ borellJ μ μ ρ - δ) :
    ∃ (C : ℝ), 0 < C ∧
      (δ ≤ ε0 / 4 →
        δ ≤ 1 →
        δ ≤ ((ε0 / (4 * C)) ^ (4 : ℕ)) * (1 - ρ).sqrt / 2 →
          ∃ (a : Fin n → ℝ) (b : ℝ),
            gaussianL1Distance' n f (cdfAffine (n := n) a b) ≤
              (1 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) *
                (δ / (1 - ρ).sqrt) ^ (1 / 4 : ℝ)) := by
  simpa [GaussianSpace] using
    (Gaussian.RobustBorell.OneFunc.robust_gaussian_stability_1_func_route2_paperSharp_wiring_final_of_mean
      (n := n) (ε0 := ε0) (hε0 := hε0)
      (f := f) (hf_meas := hf_meas) (hf_interior := hf_interior)
      (hμIoo := hμIoo) (h_mean := h_mean)
      (ρ := ρ) (hρ := hρ) (δ := δ) (hδ := hδ) (h_near_opt := h_near_opt))

/--
Arbitrary-mean robust Borell theorem with an explicit regularization scale. For `f` with values
in `[0,1]` and mean `μ ∈ (0,1)`, `0 < ε0 < 1/2`, `η > 0` with `ε0 < η/2`, and
`Δ := δ + η + 2ε0`: there is `C > 0` such that `Δ ≤ 1`, `Δ ≤ ε0/4` and
`Δ ≤ (ε0/(4C))⁴ · √(1-ρ) / 2` imply
`‖f - cdfAffine a b‖_{L¹} ≤ η + (1 + C · 2^{1/4}) · (Δ/√(1-ρ))^{1/4}` for some `a`, `b`.

Regularizing `f` to take values in `[ε0, 1 - ε0]` shifts its mean, which is why the deficit
enters through the enlarged quantity `Δ`.
-/
theorem robust_gaussian_stability_1_func_of_fixed_eps_of_mean
    (n : ℕ) (f : GaussianSpace n → ℝ)
    (hf_meas : Measurable f)
    (h_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    {μ : ℝ}
    (hμIoo : μ ∈ Set.Ioo (0 : ℝ) 1)
    (h_mean : gaussianMean n f = μ)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (ε0 : ℝ) (hε0 : 0 < ε0 ∧ ε0 < (1 / 2 : ℝ))
    (η : ℝ) (hη : 0 < η) (hεη : ε0 < η / 2)
    (δ : ℝ) (hδ : 0 < δ)
    (h_near_opt : gaussianNoiseStabilityJ' n ρ f f ≥ borellJ μ μ ρ - δ) :
    let Δ := δ + η + 2 * ε0
    ∃ C : ℝ, 0 < C ∧
      (Δ ≤ 1 →
        Δ ≤ ε0 / 4 →
        Δ ≤ ((ε0 / (4 * C)) ^ (4 : ℕ)) * (1 - ρ).sqrt / 2 →
          ∃ (a : Fin n → ℝ) (b : ℝ),
            gaussianL1Distance' n f (cdfAffine (n := n) a b) ≤
              η +
                (1 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) *
                  (Δ / (1 - ρ).sqrt) ^ (1 / 4 : ℝ)) := by
  simpa [GaussianSpace] using
    (Gaussian.RobustBorell.OneFunc.robust_gaussian_stability_1_func_route2_paperSharp_regularized_entry_of_fixed_eps_of_mean
      (n := n) (f := f) (hf_meas := hf_meas) (hf_range := h_range)
      (hμIoo := hμIoo) (h_mean := h_mean) (ρ := ρ) (hρ := hρ)
      (ε0 := ε0) (hε0 := hε0) (η := η) (hη := hη) (hεη := hεη)
      (δ := δ) (hδ := hδ) (h_near_opt := h_near_opt))

/--
**One-function robust Borell theorem for arbitrary mean** (Theorem 1.5 of Mossel–Neeman
assumes `𝔼f = 1/2`). Let `f : ℝⁿ → [0,1]` be measurable with mean `μ ∈ (0,1)`, let
`0 < ρ < 1`, `δ > 0`, and suppose `J_ρ(f, f) ≥ borellJ μ μ ρ - δ`. Then there are `ε0 > 0`,
`C > 0`, `a` and `b` with
`‖f - cdfAffine a b‖_{L¹} ≤ δ + max 1 (1/ε0) · (δ + C · (4δ/√(1-ρ))^{1/4})`.

The constants `ε0` and `C` are chosen after `f`, `ρ` and `δ`; the trivial bound `L¹ ≤ 1` is
absorbed into the factor `max 1 (1/ε0)`. Because `ε0` has no lower bound, any `ε0 ≤ δ` already
makes the right side at least `1`, so the statement carries little information as stated.
-/
theorem robust_gaussian_stability_1_func
    (n : ℕ) (f : GaussianSpace n → ℝ)
    (hf_meas : Measurable f)
    (h_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    {μ : ℝ}
    (hμIoo : μ ∈ Set.Ioo (0 : ℝ) 1)
    (h_mean : gaussianMean n f = μ)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ) (hδ : 0 < δ)
    (h_near_opt : gaussianNoiseStabilityJ' n ρ f f ≥ borellJ μ μ ρ - δ) :
    ∃ ε0 : ℝ, 0 < ε0 ∧
      ∃ C : ℝ, 0 < C ∧
        ∃ (a : Fin n → ℝ) (b : ℝ),
          gaussianL1Distance' n f (cdfAffine (n := n) a b) ≤
            δ +
              max (1 : ℝ) (1 / ε0) *
                (δ + C * ((4 * δ) / (1 - ρ).sqrt) ^ (1 / 4 : ℝ)) := by
  simpa [GaussianSpace] using
    (Gaussian.RobustBorell.OneFunc.robust_gaussian_stability_1_func_route2_paperSharp_regularized_entry_unconditional_of_mean
      (n := n) (f := f) (hf_meas := hf_meas) (hf_range := h_range)
      (hμIoo := hμIoo) (h_mean := h_mean)
      (ρ := ρ) (hρ := hρ) (δ := δ) (hδ := hδ) (h_near_opt := h_near_opt))

/--
Centered robust Borell theorem for strictly `(0,1)`-valued `f`, without a smallness
hypothesis. For every `η > 0` with `I := ∫ min(f, 1-f) > 0`, there are `C > 0`, `a` and `b`
with `‖f - cdfAffine a b‖_{L¹} ≤ max 1 (1/I) · (η + C · ((δ + η)/√(1-ρ))^{1/4})`.

The factor `max 1 (1/I)` absorbs the trivial bound `L¹ ≤ 1` in the case where the conditional
bound's smallness hypothesis fails.
-/

theorem robust_gaussian_stability_1_func_of_eta_integral_min_unconditional
    (n : ℕ) (f : GaussianSpace n → ℝ)
    (hf_meas : Measurable f)
    (h_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_strict : ∀ x, 0 < f x ∧ f x < 1)
    (h_mean : gaussianMean n f = (1/2 : ℝ))
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ) (hδ : 0 < δ)
    (h_near_opt : gaussianNoiseStabilityJ' n ρ f f ≥ borellJ (1/2) (1/2) ρ - δ)
    (η : ℝ) (hη : 0 < η)
    (hIpos :
      0 < ∫ x : GaussianSpace n, Gaussian.RobustBorell.OneFunc.min01 (f x)
        ∂(MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))) :
    ∃ (C : ℝ), 0 < C ∧
      ∃ (a : Fin n → ℝ) (b : ℝ),
        gaussianL1Distance' n f (cdfAffine (n := n) a b) ≤
          max (1 : ℝ)
              (1 /
                (∫ x : GaussianSpace n, Gaussian.RobustBorell.OneFunc.min01 (f x)
                  ∂(MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))) *
            (η + C * ((δ + η) / (1 - ρ).sqrt) ^ (1/4 : ℝ)) := by
  simpa [GaussianSpace] using
    (Gaussian.RobustBorell.OneFunc.robust_gaussian_stability_1_func_route2_paperSharp_of_eta_integral_min_unconditional
      (n := n) (f := f) (hf_meas := hf_meas) (hf_range := h_range) (hf_strict := hf_strict)
      (h_mean := h_mean) (ρ := ρ) (hρ := hρ) (δ := δ) (hδ := hδ) (h_near_opt := h_near_opt)
      (η := η) hη hIpos)

/-! ### Explicit threshold `ρ₀(ε) = cos(ε/2)` from the change of correlation -/

/--
Centered robust Borell theorem for strictly `(0,1)`-valued `f` with the explicit threshold
`cos(ε/2) < ρ`, where `0 < ε < π/2`. Write
`S := (((π/2)/√(2(1-ρ)) + 1) · δ + η) / √(1-θ)`. There are `θ ∈ [sin(ε/2), sin ε]` and `C > 0`
such that, if `η + C · S^{1/4} < ∫ min(f, 1-f)`, then
`‖f - cdfAffine a b‖_{L¹} ≤ η + C · S^{1/4}` for some `a`, `b`.

The correlation `θ` is the reduced correlation of the change-of-correlation step
(Proposition 6.8 of Mossel–Neeman), as used in the paper's proof of Theorem 1.5. This restates
`OneFunc.robust_gaussian_stability_1_func_route2_paperSharp_of_eta_assuming_lt_integral_min_change_rho_explicit`.
-/
theorem robust_gaussian_stability_1_func_of_eta_assuming_lt_integral_min_change_rho_explicit
    (ε : ℝ) (hε : 0 < ε) (hε_lt_piDiv2 : ε < π / 2)
    (n : ℕ) (f : GaussianSpace n → ℝ)
    (hf_meas : Measurable f)
    (h_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_strict : ∀ x, 0 < f x ∧ f x < 1)
    (h_mean : gaussianMean n f = (1/2 : ℝ))
    (ρ : ℝ) (hρ0 : Real.cos (ε / 2) < ρ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ) (hδ : 0 < δ)
    (h_near_opt : gaussianNoiseStabilityJ' n ρ f f ≥ borellJ (1/2) (1/2) ρ - δ)
    (η : ℝ) (hη : 0 < η) :
    ∃ θ : ℝ,
      (Real.sin (ε / 2) ≤ θ ∧ θ ≤ Real.sin ε) ∧
      ∃ C : ℝ, 0 < C ∧
        (η +
              C *
                ((((π / 2) / Real.sqrt (2 * (1 - ρ)) + 1) * δ + η) / (1 - θ).sqrt) ^
                  (1 / 4 : ℝ) <
            ∫ x : GaussianSpace n, Gaussian.RobustBorell.OneFunc.min01 (f x)
              ∂(MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) →
          ∃ (a : Fin n → ℝ) (b : ℝ),
            gaussianL1Distance' n f (cdfAffine (n := n) a b) ≤
              η +
                C *
                  ((((π / 2) / Real.sqrt (2 * (1 - ρ)) + 1) * δ + η) / (1 - θ).sqrt) ^
                    (1 / 4 : ℝ)) := by
  simpa [GaussianSpace] using
    (Gaussian.RobustBorell.OneFunc.robust_gaussian_stability_1_func_route2_paperSharp_of_eta_assuming_lt_integral_min_change_rho_explicit
      (n := n) (f := f) (hf_meas := hf_meas) (hf_range := h_range) (hf_strict := hf_strict)
      (h_mean := h_mean) (ε := ε) (hε := hε) (hε_lt_piDiv2 := hε_lt_piDiv2)
      (ρ := ρ) (hρ0 := hρ0) (hρ := hρ) (δ := δ) (hδ := hδ) (h_near_opt := h_near_opt)
      (η := η) hη)

/-! ### Explicit threshold `ρ₀(ε)`, without a strictness hypothesis -/

/--
Version of `robust_gaussian_stability_1_func_of_eta_assuming_lt_integral_min_change_rho_explicit`
for `[0,1]`-valued `f` (not necessarily strict). With
`S := (((π/2)/√(2(1-ρ)) + 1) · (δ + η) + η) / √(1-θ)`, there are `θ ∈ [sin(ε/2), sin ε]` and
`C > 0` such that `2η + C · S^{1/4} < ∫ min(f, 1-f)` implies
`‖f - cdfAffine a b‖_{L¹} ≤ 2η + C · S^{1/4}` for some `a`, `b`.

The proof regularizes `f` to a strictly `(0,1)`-valued function within `η` of it
(`GaussianRegularization.exists_regularized_for_derivative_chain`) and applies the strict
version to it.
-/
theorem robust_gaussian_stability_1_func_of_eta_assuming_lt_integral_min_change_rho_explicit_regularized
    (ε : ℝ) (hε : 0 < ε) (hε_lt_piDiv2 : ε < π / 2)
    (n : ℕ) (f : GaussianSpace n → ℝ)
    (hf_meas : Measurable f)
    (h_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (h_mean : gaussianMean n f = (1/2 : ℝ))
    (ρ : ℝ) (hρ0 : Real.cos (ε / 2) < ρ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ) (hδ : 0 < δ)
    (η : ℝ) (hη : 0 < η)
    (h_near_opt : gaussianNoiseStabilityJ' n ρ f f ≥ borellJ (1/2) (1/2) ρ - δ) :
    ∃ θ : ℝ,
      (Real.sin (ε / 2) ≤ θ ∧ θ ≤ Real.sin ε) ∧
      ∃ C : ℝ, 0 < C ∧
        (2 * η +
              C *
                ((((π / 2) / Real.sqrt (2 * (1 - ρ)) + 1) * (δ + η) + η) / (1 - θ).sqrt) ^
                  (1 / 4 : ℝ) <
            ∫ x : GaussianSpace n, Gaussian.RobustBorell.OneFunc.min01 (f x)
              ∂(MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) →
          ∃ (a : Fin n → ℝ) (b : ℝ),
            gaussianL1Distance' n f (cdfAffine (n := n) a b) ≤
              2 * η +
                C *
                  ((((π / 2) / Real.sqrt (2 * (1 - ρ)) + 1) * (δ + η) + η) / (1 - θ).sqrt) ^
                    (1 / 4 : ℝ)) := by
  simpa [GaussianSpace] using
    (Gaussian.RobustBorell.OneFunc.robust_gaussian_stability_1_func_route2_paperSharp_regularized_of_eta_assuming_lt_integral_min_change_rho_explicit
      (n := n) (f := f) (hf_meas := hf_meas) (hf_range := h_range) (h_mean := h_mean)
      (ε := ε) (hε := hε) (hε_lt_piDiv2 := hε_lt_piDiv2)
      (ρ := ρ) (hρ0 := hρ0) (hρ := hρ) (δ := δ) (hδ := hδ) (η := η) (hη := hη)
      (h_near_opt := h_near_opt))

/-- Version of
`robust_gaussian_stability_1_func_of_eta_assuming_lt_integral_min_change_rho_explicit_regularized`
without the smallness hypothesis: if `I := ∫ min(f, 1-f) > 0`, there are
`θ ∈ [sin(ε/2), sin ε]`, `C > 0`, `a` and `b` with
`‖f - cdfAffine a b‖_{L¹} ≤ max 1 (1/I) · (2η + C · S^{1/4})`, where
`S := (((π/2)/√(2(1-ρ)) + 1) · (δ + η) + η) / √(1-θ)`. -/

theorem robust_gaussian_stability_1_func_of_eta_integral_min_unconditional_change_rho_explicit_regularized
    (ε : ℝ) (hε : 0 < ε) (hε_lt_piDiv2 : ε < π / 2)
    (n : ℕ) (f : GaussianSpace n → ℝ)
    (hf_meas : Measurable f)
    (h_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (h_mean : gaussianMean n f = (1/2 : ℝ))
    (ρ : ℝ) (hρ0 : Real.cos (ε / 2) < ρ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ) (hδ : 0 < δ)
    (η : ℝ) (hη : 0 < η)
    (h_near_opt : gaussianNoiseStabilityJ' n ρ f f ≥ borellJ (1/2) (1/2) ρ - δ)
    (hIpos :
      0 < ∫ x : GaussianSpace n, Gaussian.RobustBorell.OneFunc.min01 (f x)
        ∂(MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))) :
    ∃ θ : ℝ,
      (Real.sin (ε / 2) ≤ θ ∧ θ ≤ Real.sin ε) ∧
      ∃ C : ℝ, 0 < C ∧
        ∃ (a : Fin n → ℝ) (b : ℝ),
          gaussianL1Distance' n f (cdfAffine (n := n) a b) ≤
            max (1 : ℝ)
                (1 /
                  (∫ x : GaussianSpace n, Gaussian.RobustBorell.OneFunc.min01 (f x)
                    ∂(MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))) *
              (2 * η +
                C *
                  ((((π / 2) / Real.sqrt (2 * (1 - ρ)) + 1) * (δ + η) + η) / (1 - θ).sqrt) ^
                    (1 / 4 : ℝ)) := by
  simpa [GaussianSpace] using
    (Gaussian.RobustBorell.OneFunc.robust_gaussian_stability_1_func_route2_paperSharp_regularized_of_eta_integral_min_unconditional_change_rho_explicit
      (n := n) (f := f) (hf_meas := hf_meas) (hf_range := h_range) (h_mean := h_mean)
      (ε := ε) (hε := hε) (hε_lt_piDiv2 := hε_lt_piDiv2)
      (ρ := ρ) (hρ0 := hρ0) (hρ := hρ) (δ := δ) (hδ := hδ) (η := η) (hη := hη)
      (h_near_opt := h_near_opt) (hIpos := hIpos))

/-- Version of
`robust_gaussian_stability_1_func_of_eta_integral_min_unconditional_change_rho_explicit_regularized`
with exponent `1/4 - εexp` for `0 < εexp < 1/4`: the bound becomes
`max 1 (1/I) · (2η + (2 + C · 2^{1/4}) · S^{1/4 - εexp})`. For `S ≤ 1` this follows from
`S^{1/4} ≤ S^{1/4 - εexp}`; for `S > 1` the trivial bound `L¹ ≤ 1` is absorbed. -/

theorem robust_gaussian_stability_1_func_of_eta_integral_min_unconditional_change_rho_explicit_regularized_sub_eps
    (εexp : ℝ) (hεexp : 0 < εexp) (hεexp_lt : εexp < (1/4 : ℝ))
    (εang : ℝ) (hεang : 0 < εang) (hεang_lt_piDiv2 : εang < π / 2)
    (n : ℕ) (f : GaussianSpace n → ℝ)
    (hf_meas : Measurable f)
    (h_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (h_mean : gaussianMean n f = (1/2 : ℝ))
    (ρ : ℝ) (hρ0 : Real.cos (εang / 2) < ρ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ) (hδ : 0 < δ)
    (η : ℝ) (hη : 0 < η)
    (h_near_opt : gaussianNoiseStabilityJ' n ρ f f ≥ borellJ (1/2) (1/2) ρ - δ)
    (hIpos :
      0 < ∫ x : GaussianSpace n, Gaussian.RobustBorell.OneFunc.min01 (f x)
        ∂(MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))) :
    ∃ θ : ℝ,
      (Real.sin (εang / 2) ≤ θ ∧ θ ≤ Real.sin εang) ∧
      ∃ C : ℝ, 0 < C ∧
        ∃ (a : Fin n → ℝ) (b : ℝ),
          gaussianL1Distance' n f (cdfAffine (n := n) a b) ≤
            (max (1 : ℝ)
                  (1 /
                    (∫ x : GaussianSpace n, Gaussian.RobustBorell.OneFunc.min01 (f x)
                      ∂(MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))))) *
              (2 * η +
                (2 + C * Real.rpow (2 : ℝ) (1 / 4 : ℝ)) *
                  Real.rpow
                    ((((π / 2) / Real.sqrt (2 * (1 - ρ)) + 1) * (δ + η) + η) / (1 - θ).sqrt)
                    ((1 / 4 : ℝ) - εexp)) := by
  classical
  obtain ⟨θ, hθ_interval, C, hC, a, b, hL1⟩ :=
    robust_gaussian_stability_1_func_of_eta_integral_min_unconditional_change_rho_explicit_regularized
      (ε := εang) (hε := hεang) (hε_lt_piDiv2 := hεang_lt_piDiv2)
      (n := n) (f := f) (hf_meas := hf_meas) (h_range := h_range) (h_mean := h_mean)
      (ρ := ρ) (hρ0 := hρ0) (hρ := hρ) (δ := δ) (hδ := hδ) (η := η) (hη := hη)
      (h_near_opt := h_near_opt) (hIpos := hIpos)
  refine ⟨θ, hθ_interval, C, hC, ?_⟩
  -- Set up the scale `x`.
  set x : ℝ :=
      ((((π / 2) / Real.sqrt (2 * (1 - ρ)) + 1) * (δ + η) + η) / (1 - θ).sqrt) with hx
  have hx_nonneg : 0 ≤ x := by
    have hnum : 0 ≤ (((π / 2) / Real.sqrt (2 * (1 - ρ)) + 1) * (δ + η) + η) := by
      have : 0 ≤ ((π / 2) / Real.sqrt (2 * (1 - ρ)) + 1) := by
        have hsqrt_pos : 0 < Real.sqrt (2 * (1 - ρ)) := by
          have : 0 < 2 * (1 - ρ) := by nlinarith [hρ.2]
          exact Real.sqrt_pos.2 this
        have : 0 < (π / 2) / Real.sqrt (2 * (1 - ρ)) := div_pos (by positivity) hsqrt_pos
        linarith
      have : 0 ≤ δ + η := by nlinarith [le_of_lt hδ, le_of_lt hη]
      have : 0 ≤ ((π / 2) / Real.sqrt (2 * (1 - ρ)) + 1) * (δ + η) := mul_nonneg (by linarith) this
      nlinarith [le_of_lt hη]
    have hden : 0 ≤ (1 - θ).sqrt := Real.sqrt_nonneg _
    have : 0 ≤ (((π / 2) / Real.sqrt (2 * (1 - ρ)) + 1) * (δ + η) + η) / (1 - θ).sqrt :=
      div_nonneg hnum hden
    simpa [x, hx] using this

  by_cases hx1 : x ≤ 1
  · -- Small-scale: `x^(1/4) ≤ x^(1/4-εexp)`.
    have hx_pos : 0 < x := by
      have hden_pos : 0 < (1 - θ).sqrt := by
        have hθ_lt_one : θ < 1 := by
          have hsin_lt : Real.sin εang < Real.sin (Real.pi / 2) := by
            have hε_lb : -(Real.pi / 2) ≤ εang := by
              have : 0 ≤ εang := le_of_lt hεang
              linarith [this, Real.pi_pos]
            exact Real.sin_lt_sin_of_lt_of_le_pi_div_two hε_lb (le_rfl) hεang_lt_piDiv2
          have hsin_lt_one : Real.sin εang < 1 := by simpa [Real.sin_pi_div_two] using hsin_lt
          exact lt_of_le_of_lt hθ_interval.2 hsin_lt_one
        have : 0 < 1 - θ := sub_pos.2 hθ_lt_one
        exact Real.sqrt_pos.2 this
      have hnum_pos : 0 < (((π / 2) / Real.sqrt (2 * (1 - ρ)) + 1) * (δ + η) + η) := by
        have hA0 : 0 ≤ ((π / 2) / Real.sqrt (2 * (1 - ρ)) + 1) := by
          have hsqrt_pos : 0 < Real.sqrt (2 * (1 - ρ)) := by
            have : 0 < 2 * (1 - ρ) := by nlinarith [hρ.2]
            exact Real.sqrt_pos.2 this
          have hpos : 0 < (π / 2) / Real.sqrt (2 * (1 - ρ)) := div_pos (by positivity) hsqrt_pos
          linarith [hpos]
        have hB0 : 0 ≤ δ + η := by nlinarith [le_of_lt hδ, le_of_lt hη]
        have hmul0 : 0 ≤ ((π / 2) / Real.sqrt (2 * (1 - ρ)) + 1) * (δ + η) := mul_nonneg hA0 hB0
        have hge : η ≤ ((π / 2) / Real.sqrt (2 * (1 - ρ)) + 1) * (δ + η) + η := by
          linarith [hmul0]
        exact lt_of_lt_of_le hη hge
      have : 0 < (((π / 2) / Real.sqrt (2 * (1 - ρ)) + 1) * (δ + η) + η) / (1 - θ).sqrt :=
        div_pos hnum_pos hden_pos
      simpa [x, hx] using this
    have hpow :
        x ^ (1 / 4 : ℝ) ≤ x ^ (1 / 4 - εexp : ℝ) := by
      have hle : (1 / 4 - εexp : ℝ) ≤ (1 / 4 : ℝ) := by linarith
      simpa using (Real.rpow_le_rpow_of_exponent_ge hx_pos hx1 hle)
    have hconst0 : 0 ≤ (2 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) := by positivity
    have hconst_ge : (C : ℝ) ≤ (2 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) := by
      have : 0 ≤ (2 : ℝ) ^ (1 / 4 : ℝ) := by positivity
      have : C ≤ C * (2 : ℝ) ^ (1 / 4 : ℝ) := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) := by
          -- `2^(1/4) ≥ 1`.
          have : (1 : ℝ) ≤ (2 : ℝ) := by norm_num
          simpa using (Real.one_le_rpow this (by positivity : (0 : ℝ) ≤ (1 / 4 : ℝ)))
        nlinarith [this, le_of_lt hC]
      linarith
    -- Keep the witness `a, b` of the `1/4`-power bound.
    refine ⟨a, b, ?_⟩
    have hmul_mono :
        max (1 : ℝ) (1 /
          (∫ x : GaussianSpace n, Gaussian.RobustBorell.OneFunc.min01 (f x)
            ∂(MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))) *
          (2 * η + C * x ^ (1 / 4 : ℝ)) ≤
        max (1 : ℝ) (1 /
          (∫ x : GaussianSpace n, Gaussian.RobustBorell.OneFunc.min01 (f x)
            ∂(MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))) *
          (2 * η + (2 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) * x ^ (1 / 4 - εexp : ℝ)) := by
      have hmax0 :
          0 ≤ max (1 : ℝ) (1 /
            (∫ x : GaussianSpace n, Gaussian.RobustBorell.OneFunc.min01 (f x)
              ∂(MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))) := by
        exact le_trans (by norm_num) (le_max_left _ _)
      have hterm :
          2 * η + C * x ^ (1 / 4 : ℝ) ≤ 2 * η + (2 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) * x ^ (1 / 4 - εexp : ℝ) := by
        have hxpow0 : 0 ≤ x ^ (1 / 4 - εexp : ℝ) := by
          have : 0 ≤ x := hx_nonneg
          exact Real.rpow_nonneg this _
        have hxpow1 : x ^ (1 / 4 : ℝ) ≤ x ^ (1 / 4 - εexp : ℝ) := hpow
        have hmul1 : C * x ^ (1 / 4 : ℝ) ≤ C * x ^ (1 / 4 - εexp : ℝ) :=
          mul_le_mul_of_nonneg_left hxpow1 (le_of_lt hC)
        have hmul2 : C * x ^ (1 / 4 - εexp : ℝ) ≤ (2 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) * x ^ (1 / 4 - εexp : ℝ) :=
          mul_le_mul_of_nonneg_right hconst_ge hxpow0
        nlinarith [hmul1, hmul2]
      exact mul_le_mul_of_nonneg_left hterm hmax0
    -- Rewrite the provided bound into the `x` notation and apply monotonicity.
    have hL1' :
        gaussianL1Distance' n f (cdfAffine (n := n) a b) ≤
          max (1 : ℝ)
              (1 /
                (∫ x : GaussianSpace n, Gaussian.RobustBorell.OneFunc.min01 (f x)
                  ∂(MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))) *
            (2 * η + C * x ^ (1 / 4 : ℝ)) := by
      simpa [x, hx] using hL1
    exact le_trans hL1' (by
      simpa [x, hx] using hmul_mono)
  · -- Large-scale: use the trivial bound `L¹ ≤ 1` and absorb it.
    have hx1' : 1 < x := lt_of_not_ge hx1
    refine ⟨0, 0, ?_⟩
    have h_cdf01 : ∀ z, 0 ≤ cdfAffine (n := n) 0 0 z ∧ cdfAffine (n := n) 0 0 z ≤ 1 := by
      intro z
      exact ⟨stdNormalCDF_nonneg _, stdNormalCDF_le_one _⟩
    have h_cdf_meas : Measurable (cdfAffine (n := n) 0 0) := by
      have : cdfAffine (n := n) (0 : Fin n → ℝ) (0 : ℝ) = fun _ => stdNormalCDF 0 := by
        funext z
        simp [cdfAffine]
      simp [this]
    have hL1_le_one :
        gaussianL1Distance' n f (cdfAffine (n := n) 0 0) ≤ 1 :=
      gaussianL1Distance'_le_one_of_range01 (n := n)
        (g := f) (h := cdfAffine (n := n) 0 0)
        (hg01 := h_range) (hh01 := h_cdf01)
        (hg_meas := hf_meas) (hh_meas := h_cdf_meas)
    have hxpow_ge_one : (1 : ℝ) ≤ x ^ (1 / 4 - εexp : ℝ) := by
      have hx_ge_one : (1 : ℝ) ≤ x := le_of_lt hx1'
      have hexp_nonneg : 0 ≤ (1 / 4 - εexp : ℝ) := by linarith
      simpa using (Real.one_le_rpow hx_ge_one hexp_nonneg)
    have hconst_ge_one : (1 : ℝ) ≤ (2 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) := by
      have : 0 ≤ C * (2 : ℝ) ^ (1 / 4 : ℝ) := by positivity
      linarith
    have hEpos : 0 ≤ (2 * η + (2 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) * x ^ (1 / 4 - εexp : ℝ)) := by
      have : 0 ≤ 2 * η := by nlinarith [le_of_lt hη]
      have : 0 ≤ (2 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) * x ^ (1 / 4 - εexp : ℝ) := by
        positivity [hx_nonneg]
      linarith
    have hmax_ge : (1 : ℝ) ≤ max (1 : ℝ)
        (1 /
          (∫ x : GaussianSpace n, Gaussian.RobustBorell.OneFunc.min01 (f x)
            ∂(MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))) :=
      le_max_left _ _
    have hmain :
        (1 : ℝ) ≤
            max (1 : ℝ)
                (1 /
                  (∫ x : GaussianSpace n, Gaussian.RobustBorell.OneFunc.min01 (f x)
                    ∂(MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))) *
              (2 * η +
                (2 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) * x ^ (1 / 4 - εexp : ℝ)) := by
      have : (1 : ℝ) ≤ (2 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) * x ^ (1 / 4 - εexp : ℝ) := by
        have hconst0 : 0 ≤ (2 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) := by positivity
        have : (1 : ℝ) * (1 : ℝ) ≤ (2 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) * x ^ (1 / 4 - εexp : ℝ) :=
          mul_le_mul hconst_ge_one hxpow_ge_one (by norm_num) hconst0
        simpa using this
      have : (1 : ℝ) ≤ (2 * η + (2 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) * x ^ (1 / 4 - εexp : ℝ)) := by
        linarith [this, le_of_lt hη]
      have hmul := mul_le_mul_of_nonneg_right hmax_ge hEpos
      have hE_ge_one :
          (1 : ℝ) ≤ 2 * η + (2 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) * x ^ (1 / 4 - εexp : ℝ) := by
        linarith [this, le_of_lt hη]
      have hmax0 :
          0 ≤ max (1 : ℝ)
              (1 /
                (∫ x : GaussianSpace n, Gaussian.RobustBorell.OneFunc.min01 (f x)
                  ∂(MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))) := by
        exact le_trans (by norm_num) (le_max_left _ _)
      have : (1 : ℝ) * (1 : ℝ) ≤
          max (1 : ℝ)
              (1 /
                (∫ x : GaussianSpace n, Gaussian.RobustBorell.OneFunc.min01 (f x)
                  ∂(MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))) *
            (2 * η + (2 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) * x ^ (1 / 4 - εexp : ℝ)) := by
        exact mul_le_mul hmax_ge hE_ge_one (by norm_num) hmax0
      simpa using this
    exact le_trans hL1_le_one (by
      simpa [x, hx] using hmain)

/-! ### The `1/4 - ε` exponent of Theorem 1.5 -/

/--
Centered form of Theorem 1.5 of Mossel–Neeman with exponent `1/4 - ε`, for `0 < ε < 1/4`. Under
the hypotheses of `robust_gaussian_stability_1_func_half`, there is `C > 0` such that, if
`δ ≤ 1`, there is `ε0 > 0` for which `2δ ≤ ε0/4` and `2δ ≤ (ε0/(4C))⁴ · √(1-ρ) / 2` imply
`‖f - cdfAffine a b‖_{L¹} ≤ δ + (1 + C · 2^{1/4}) · (2δ/√(1-ρ))^{1/4 - ε}` for some `a`, `b`.

The `1/4`-power bound `robust_gaussian_stability_1_func_half` is stronger.
-/
theorem robust_gaussian_stability_1_func_sub_eps
    (ε : ℝ) (hε : 0 < ε) (hε_lt : ε < (1/4 : ℝ))
    (n : ℕ) (f : GaussianSpace n → ℝ)
    (hf_meas : Measurable f)
    (h_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (h_mean : gaussianMean n f = (1/2 : ℝ))
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ) (hδ : 0 < δ)
    (h_near_opt : gaussianNoiseStabilityJ' n ρ f f ≥ borellJ (1/2) (1/2) ρ - δ) :
    ∃ (C : ℝ), 0 < C ∧
      (δ ≤ 1 →
        ∃ ε0 : ℝ, 0 < ε0 ∧
          (2 * δ ≤ ε0 / 4 →
            2 * δ ≤ ((ε0 / (4 * C)) ^ (4 : ℕ)) * (1 - ρ).sqrt / 2 →
              ∃ (a : Fin n → ℝ) (b : ℝ),
                gaussianL1Distance' n f (cdfAffine (n := n) a b) ≤
                  δ +
                    (1 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) *
                      ((2 * δ) / (1 - ρ).sqrt) ^ (1 / 4 - ε : ℝ))) := by
  simpa using
    (Gaussian.RobustBorell.OneFunc.robust_gaussian_stability_1_func_route2_paperSharp_regularized_entry_sub_eps
      (n := n) (ε := ε) (hε := hε) (hε_lt := hε_lt)
      (f := f) (hf_meas := hf_meas) (hf_range := h_range) (h_mean := h_mean)
      (ρ := ρ) (hρ := hρ) (δ := δ) (hδ := hδ) (h_near_opt := h_near_opt))

/--
Variant of `robust_gaussian_stability_1_func_sub_eps` in which the additive `δ` is absorbed into
the main term: under the same smallness conditions,
`‖f - cdfAffine a b‖_{L¹} ≤ (2 + C · 2^{1/4}) · (2δ/√(1-ρ))^{1/4 - ε}`.
-/
theorem robust_gaussian_stability_1_func_sub_eps_oneScale
    (ε : ℝ) (hε : 0 < ε) (hε_lt : ε < (1/4 : ℝ))
    (n : ℕ) (f : GaussianSpace n → ℝ)
    (hf_meas : Measurable f)
    (h_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (h_mean : gaussianMean n f = (1/2 : ℝ))
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ) (hδ : 0 < δ)
    (h_near_opt : gaussianNoiseStabilityJ' n ρ f f ≥ borellJ (1/2) (1/2) ρ - δ) :
    ∃ (C : ℝ), 0 < C ∧
      (δ ≤ 1 →
        ∃ ε0 : ℝ, 0 < ε0 ∧
          (2 * δ ≤ ε0 / 4 →
            2 * δ ≤ ((ε0 / (4 * C)) ^ (4 : ℕ)) * (1 - ρ).sqrt / 2 →
              ∃ (a : Fin n → ℝ) (b : ℝ),
                gaussianL1Distance' n f (cdfAffine (n := n) a b) ≤
                  (2 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) *
                    ((2 * δ) / (1 - ρ).sqrt) ^ (1 / 4 - ε : ℝ))) := by
  simpa using
    (Gaussian.RobustBorell.OneFunc.robust_gaussian_stability_1_func_route2_paperSharp_regularized_entry_sub_eps_oneScale
      (n := n) (ε := ε) (hε := hε) (hε_lt := hε_lt)
      (f := f) (hf_meas := hf_meas) (hf_range := h_range) (h_mean := h_mean)
      (ρ := ρ) (hρ := hρ) (δ := δ) (hδ := hδ) (h_near_opt := h_near_opt))

end Gaussian.RobustBorell
