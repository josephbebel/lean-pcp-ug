import Gaussian.NoiseStability.BorellDefs
import Gaussian.Bivariate.Interval
import Gaussian.Bivariate.LinearForm
import Gaussian.NoiseStability.Coupling
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory Classical

variable {n : ℕ}

/-!
# Crossing probability and the Borell `J` halfspace identity

Facts about `crossingProb ρ A = 1/2 - Stab_ρ(A)` on Gaussian space: for a halfspace `H` of
Gaussian measure `1/2`, `Stab_ρ(H) = J(1/2, 1/2; ρ)` (`halfspace_crossing_eq_borellJ`), and the
noise-stability deficit of `A` equals its excess crossing probability over such a halfspace
(`crossing_deficit_eq`).
-/

/-- The crossing probability `1/2 - Stab_ρ(A)` of a set `A` under `ρ`-correlated Gaussians,
where `Stab_ρ(A) = Pr(X ∈ A, Y ∈ A)` is `gaussianNoiseStabilitySet A ρ`.

When `A` is measurable of Gaussian measure `1/2`, this is `Pr(X ∈ A, Y ∉ A)`
(`crossingProb_eq_measureReal_crossing`). -/
noncomputable def crossingProb (ρ : ℝ) (A : Set (Fin n → ℝ)) : ℝ :=
  (1 : ℝ)/2 - gaussianNoiseStabilitySet A ρ

/-- **Halfspace Crossing Identity**

For any halfspace H of measure 1/2, the noise stability equals J(1/2,1/2;ρ).
Equivalently, crossingProb ρ H = 1/2 - J(1/2,1/2;ρ). This is the equality case of the union
bound in the proof of Proposition 6.8 of Mossel–Neeman, *Robust optimality of Gaussian noise
stability*.

The proof is a direct computation: the measure-1/2 condition forces the halfspace to be
centered, `{x | ⟨a, x⟩ ≥ 0}`, and `(⟨a, X⟩/|a|, ⟨a, Y⟩/|a|)` is a standard bivariate Gaussian
with correlation `ρ`. -/
lemma halfspace_crossing_eq_borellJ
    (H : Set (Fin n → ℝ)) (hH : IsHalfspace H) (hμ : gaussianMeasure H = 1/2) (ρ : ℝ) :
    crossingProb ρ H = (1:ℝ)/2 - borellJ (1/2) (1/2) ρ := by
  unfold crossingProb
  -- It suffices to show `Stab_ρ(H) = J(1/2, 1/2; ρ)`.
  suffices h_stab : gaussianNoiseStabilitySet H ρ = borellJ (1/2) (1/2) ρ by
    rw [h_stab]

  -- `n = 0` is impossible: every halfspace in `ℝ⁰` is `∅` or everything, of measure 0 or 1.
  rcases n with _ | n'
  · -- `n = 0`
    exfalso
    unfold IsHalfspace IsHalfspace' at hH
    obtain ⟨a, b, hH_eq⟩ := hH
    have h_sum_zero : ∀ x : Fin 0 → ℝ, ∑ i : Fin 0, a i * x i = 0 := fun x => Finset.sum_empty
    simp only [hH_eq, h_sum_zero] at hμ
    by_cases hb : b ≤ 0
    · -- `b ≤ 0`: `H` is everything, of measure 1
      have hH_univ : {x : Fin 0 → ℝ | (0:ℝ) ≥ b} = Set.univ := by
        ext x; simp [hb]
      unfold gaussianMeasure gaussianMeasure' at hμ
      simp only [hH_univ] at hμ
      have h_one : (MeasureTheory.Measure.pi (fun _ : Fin 0 => ProbabilityTheory.gaussianReal 0 1)
          Set.univ).toReal = 1 := by
        rw [MeasureTheory.Measure.pi_univ]
        simp
      rw [h_one] at hμ
      norm_num at hμ
    · -- `b > 0`: `H = ∅`
      push Not at hb
      have hH_empty : {x : Fin 0 → ℝ | (0:ℝ) ≥ b} = ∅ := by
        ext x; simp; linarith
      unfold gaussianMeasure gaussianMeasure' at hμ
      simp only [hH_empty, MeasureTheory.measure_empty, ENNReal.toReal_zero] at hμ
      norm_num at hμ

  unfold IsHalfspace IsHalfspace' at hH
  obtain ⟨a, b, hH_eq⟩ := hH

  have h_quantile : stdNormalQuantile (1/2) = 0 := stdNormalQuantile_half
  have h_half_bounds : (0:ℝ) < 1/2 ∧ (1/2 : ℝ) < 1 := by norm_num

  -- `J(1/2, 1/2; ρ)` is the bivariate Gaussian measure of `Iic 0 ×ˢ Iic 0`, since `Φ⁻¹(1/2) = 0`.
  have h_borellJ_def : borellJ (1/2) (1/2) ρ =
      (bivariateGaussian ρ).real (Set.Iic 0 ×ˢ Set.Iic 0) := by
    unfold borellJ
    simp only [show ¬(((1:ℝ)/2) ≤ 0 ∨ ((1:ℝ)/2) ≤ 0) by norm_num, ite_false,
               show ¬(((1:ℝ)/2) ≥ 1) by norm_num, and_self]
    simp only [h_quantile]

  -- By symmetry, the quadrants `Ici 0 ×ˢ Ici 0` and `Iic 0 ×ˢ Iic 0` have the same measure
  -- (`bivariateGaussian_Ici_eq_Iic`).
  have h_symm : (bivariateGaussian ρ).real (Set.Ici 0 ×ˢ Set.Ici 0) =
      (bivariateGaussian ρ).real (Set.Iic 0 ×ˢ Set.Iic 0) := by
    have h := bivariateGaussian_Ici_eq_Iic ρ 0
    simp only [neg_zero] at h
    exact h

  -- The measure-1/2 condition forces the threshold `b` to be 0: if `a = 0` the halfspace has
  -- measure 0 or 1, and otherwise its measure is `1 - Φ(b/|a|)`, which is `1/2` only at `b = 0`.

  have h_centered : b = 0 := by

    set σ_sq := ∑ i : Fin (n' + 1), (a i)^2 with hσ_sq_def
    have hσ_sq_nonneg : 0 ≤ σ_sq := Finset.sum_nonneg (fun i _ => sq_nonneg (a i))

    by_cases hσ_zero : σ_sq = 0
    · -- `a = 0`: the halfspace has measure 0 or 1
      exfalso
      have h_all_zero : ∀ i, a i = 0 := by
        intro i
        have h := Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (a j)) |>.mp hσ_zero
        have hi : i ∈ Finset.univ := Finset.mem_univ i
        exact sq_eq_zero_iff.mp (h i hi)
      have h_sum_zero : ∀ x : Fin (n' + 1) → ℝ, ∑ i, a i * x i = 0 := by
        intro x
        simp only [h_all_zero, zero_mul, Finset.sum_const_zero]
      simp only [hH_eq, h_sum_zero] at hμ
      by_cases hb : b ≤ 0
      · -- `b ≤ 0`: `H` is everything, of measure 1
        have hH_univ : {x : Fin (n' + 1) → ℝ | (0:ℝ) ≥ b} = Set.univ := by
          ext x; simp [hb]
        unfold gaussianMeasure gaussianMeasure' at hμ
        simp only [hH_univ] at hμ
        have h_one : (MeasureTheory.Measure.pi
            (fun _ : Fin (n' + 1) => ProbabilityTheory.gaussianReal 0 1)
            Set.univ).toReal = 1 := by
          rw [MeasureTheory.Measure.pi_univ]
          simp
        rw [h_one] at hμ
        norm_num at hμ
      · -- `b > 0`: `H = ∅`
        push Not at hb
        have hH_empty : {x : Fin (n' + 1) → ℝ | (0:ℝ) ≥ b} = ∅ := by
          ext x; simp; linarith
        unfold gaussianMeasure gaussianMeasure' at hμ
        simp only [hH_empty, MeasureTheory.measure_empty, ENNReal.toReal_zero] at hμ
        norm_num at hμ

    · -- `a ≠ 0`: `γ(H) = 1 - Φ(b/|a|)`, and `Φ` is injective
      have hσ_sq_pos : 0 < σ_sq := lt_of_le_of_ne hσ_sq_nonneg (Ne.symm hσ_zero)
      have hσ_pos : 0 < Real.sqrt σ_sq := Real.sqrt_pos_of_pos hσ_sq_pos
      set σ := Real.sqrt σ_sq with hσ_def

      have h_measure : (MeasureTheory.Measure.pi
          (fun _ : Fin (n' + 1) => ProbabilityTheory.gaussianReal 0 1)
          {x | ∑ i, a i * x i ≥ b}).toReal = 1 - stdNormalCDF (b / σ) := by
        exact gaussianMeasure_halfspace_linearForm (n' + 1) a b hσ_sq_pos

      unfold gaussianMeasure gaussianMeasure' at hμ
      rw [hH_eq] at hμ
      rw [h_measure] at hμ
      have h_cdf_eq : stdNormalCDF (b / σ) = 1 / 2 := by linarith

      have h_cdf_zero : stdNormalCDF 0 = 1 / 2 := stdNormalCDF_zero
      have h_ratio_zero : b / σ = 0 := stdNormalCDF_injective (by rw [h_cdf_eq, h_cdf_zero])

      have h_b_zero : b = 0 := by
        have := div_eq_zero_iff.mp h_ratio_zero
        cases this with
        | inl h => exact h
        | inr h => exfalso; exact (ne_of_gt hσ_pos) h
      exact h_b_zero

  have hH_centered : H = {x | ∑ i, a i * x i ≥ (0:ℝ)} := by rw [hH_eq, h_centered]

  -- `Stab_ρ` of the centered halfspace `{⟨a, x⟩ ≥ 0}`: under the correlated pair `(X, Y)`,
  -- `(⟨a, X⟩/|a|, ⟨a, Y⟩/|a|)` has law `bivariateGaussian ρ` (`bivariateGaussian_linearForm_map`),
  -- so `Stab_ρ = Pr(⟨a, X⟩ ≥ 0, ⟨a, Y⟩ ≥ 0)` is the measure of the quadrant `Ici 0 ×ˢ Ici 0`.
  set σ_sq := ∑ i : Fin (n' + 1), (a i)^2 with hσ_sq_def
  have hσ_sq_nonneg : 0 ≤ σ_sq := Finset.sum_nonneg (fun i _ => sq_nonneg (a i))
  -- `|a|² > 0`, as `a = 0` would make `H` everything
  have hσ_sq_pos : 0 < σ_sq := by
    by_contra h_not_pos
    push Not at h_not_pos
    have hσ_zero : σ_sq = 0 := le_antisymm h_not_pos hσ_sq_nonneg
    have h_all_zero : ∀ i, a i = 0 := by
      intro i
      have h := Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (a j)) |>.mp hσ_zero
      exact sq_eq_zero_iff.mp (h i (Finset.mem_univ i))
    have h_sum_zero : ∀ x : Fin (n' + 1) → ℝ, ∑ i, a i * x i = 0 := by
      intro x; simp only [h_all_zero, zero_mul, Finset.sum_const_zero]
    have hset_eq : {x : Fin (n' + 1) → ℝ | ∑ i, a i * x i ≥ 0} = Set.univ := by
      ext x; simp only [Set.mem_ofPred_eq, h_sum_zero x, le_refl, Set.mem_univ]
    have hH_univ : H = Set.univ := by rw [hH_centered, hset_eq]
    have h_meas_one : gaussianMeasure (Set.univ : Set (Fin (n' + 1) → ℝ)) = 1 := by
      unfold gaussianMeasure gaussianMeasure'
      simp_all
    rw [hH_univ, h_meas_one] at hμ
    norm_num at hμ
  have hσ_pos : 0 < Real.sqrt σ_sq := Real.sqrt_pos_of_pos hσ_sq_pos
  set σ := Real.sqrt σ_sq with hσ_def

  calc gaussianNoiseStabilitySet H ρ
      = gaussianNoiseStabilitySet {x | ∑ i, a i * x i ≥ (0:ℝ)} ρ := by rw [hH_centered]
    _ = (bivariateGaussian ρ).real (Set.Ici 0 ×ˢ Set.Ici 0) := by
          unfold gaussianNoiseStabilitySet gaussianNoiseStabilitySet' gaussianNoiseStability setIndicator'
          -- The integrand is the indicator of `Lσ⁻¹(Ici 0 ×ˢ Ici 0)`; push forward along `Lσ`.

          let Lσ : (Fin (n' + 1) → ℝ × ℝ) → ℝ × ℝ := fun xy =>
            (∑ i, a i * (xy i).1 / σ, ∑ i, a i * (xy i).2 / σ)

          have h_push := bivariateGaussian_linearForm_map (n' + 1) a ρ hσ_sq_pos



          let μn := MeasureTheory.Measure.pi (fun _ : Fin (n' + 1) => bivariateGaussian ρ)


          have h_Lσ_fst : ∀ xy : Fin (n' + 1) → ℝ × ℝ,
              (Lσ xy).1 = (∑ i, a i * (xy i).1) / σ := by
            intro xy; simp only [Lσ, Finset.sum_div]
          have h_Lσ_snd : ∀ xy : Fin (n' + 1) → ℝ × ℝ,
              (Lσ xy).2 = (∑ i, a i * (xy i).2) / σ := by
            intro xy; simp only [Lσ, Finset.sum_div]

          have h_integrand_eq : ∀ xy : Fin (n' + 1) → ℝ × ℝ,
              (if (∑ i, a i * (xy i).1) ≥ 0 then (1:ℝ) else 0) *
              (if (∑ i, a i * (xy i).2) ≥ 0 then (1:ℝ) else 0) =
              Set.indicator (Lσ ⁻¹' (Set.Ici 0 ×ˢ Set.Ici 0)) 1 xy := by
            intro xy
            simp only [Set.indicator, Set.mem_preimage, Set.mem_prod, Set.mem_Ici,
                       h_Lσ_fst, h_Lσ_snd, Pi.one_apply]
            have h1 : (∑ i, a i * (xy i).1 ≥ 0) ↔ ((∑ i, a i * (xy i).1) / σ ≥ 0) := by
              constructor
              · intro h; exact div_nonneg h (le_of_lt hσ_pos)
              · intro h
                have := mul_nonneg h (le_of_lt hσ_pos)
                rwa [div_mul_cancel₀ _ (ne_of_gt hσ_pos)] at this
            have h2 : (∑ i, a i * (xy i).2 ≥ 0) ↔ ((∑ i, a i * (xy i).2) / σ ≥ 0) := by
              constructor
              · intro h; exact div_nonneg h (le_of_lt hσ_pos)
              · intro h
                have := mul_nonneg h (le_of_lt hσ_pos)
                rwa [div_mul_cancel₀ _ (ne_of_gt hσ_pos)] at this
            -- Four sign cases
            by_cases hx : (∑ i, a i * (xy i).1) ≥ 0
            · by_cases hy : (∑ i, a i * (xy i).2) ≥ 0
              · -- both forms nonnegative: both sides are 1
                simp only [hx, hy, ↓reduceIte, mul_one, h1.mp hx, h2.mp hy, and_self]
              · -- `⟨a, y⟩ < 0`: both sides are 0
                simp only [hx, hy, ↓reduceIte, mul_zero]
                rw [ite_eq_right]; push Not
                intro _; exact div_neg_of_neg_of_pos (not_le.mp hy) hσ_pos
            · by_cases hy : (∑ i, a i * (xy i).2) ≥ 0
              · -- `⟨a, x⟩ < 0`: both sides are 0
                simp only [hx, hy, ↓reduceIte, zero_mul]
                rw [ite_eq_right]; push Not
                exact fun h => (hx (h1.mpr h)).elim
              · -- both forms negative: both sides are 0
                simp only [hx, hy, ↓reduceIte, zero_mul]
                rw [ite_eq_right]; push Not
                exact fun h => (hx (h1.mpr h)).elim

          simp only [Set.mem_ofPred_eq]
          have h_int_eq : (∫ xy, (if ∑ i, a i * (xy i).1 ≥ 0 then (1:ℝ) else 0) *
              (if ∑ i, a i * (xy i).2 ≥ 0 then 1 else 0) ∂μn) =
              ∫ xy, Set.indicator (Lσ ⁻¹' (Set.Ici 0 ×ˢ Set.Ici 0)) 1 xy ∂μn := by
            congr 1; ext xy; exact h_integrand_eq xy
          rw [h_int_eq]

          -- Integral of an indicator, then the pushforward measure
          let S := Set.Ici (0:ℝ) ×ˢ Set.Ici (0:ℝ)

          have hS_meas : MeasurableSet S :=
            MeasurableSet.prod measurableSet_Ici measurableSet_Ici

          have hLσ_meas : Measurable Lσ := by
            apply Measurable.prodMk
            · apply Finset.measurable_sum; intro i _
              apply Measurable.div_const
              exact measurable_const.mul (measurable_pi_apply i).fst
            · apply Finset.measurable_sum; intro i _
              apply Measurable.div_const
              exact measurable_const.mul (measurable_pi_apply i).snd

          have hPreimage_meas : MeasurableSet (Lσ ⁻¹' S) := hLσ_meas hS_meas

          rw [MeasureTheory.integral_indicator_one hPreimage_meas]

          have h_preimage_eq : μn (Lσ ⁻¹' S) = (μn.map Lσ) S := by
            rw [MeasureTheory.Measure.map_apply hLσ_meas hS_meas]

          unfold MeasureTheory.Measure.real
          rw [h_preimage_eq, h_push]
    _ = (bivariateGaussian ρ).real (Set.Iic 0 ×ˢ Set.Iic 0) := h_symm
    _ = borellJ (1/2) (1/2) ρ := h_borellJ_def.symm

/-- The crossing-deficit identity:
`crossingProb ρ A - (1/2 - J(1/2, 1/2; ρ)) = J(1/2, 1/2; ρ) - Stab_ρ(A)`.

By `halfspace_crossing_eq_borellJ`, `1/2 - J(1/2, 1/2; ρ)` is the crossing probability of any
halfspace of Gaussian measure `1/2`, so the noise-stability deficit of `A` equals its excess
crossing probability over such a halfspace. The proof is algebraic. -/
lemma crossing_deficit_eq
    (A : Set (Fin n → ℝ)) (ρ : ℝ) :
    crossingProb ρ A - ((1:ℝ)/2 - borellJ (1/2) (1/2) ρ) =
    borellJ (1/2) (1/2) ρ - gaussianNoiseStabilitySet A ρ := by
  unfold crossingProb
  ring

end Gaussian
