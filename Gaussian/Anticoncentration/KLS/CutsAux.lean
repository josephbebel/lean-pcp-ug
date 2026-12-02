import Gaussian.Anticoncentration.KLS.Defs
import Gaussian.Anticoncentration.KLS.LogConcaveMeasure
import Gaussian.Anticoncentration.KLS.Maximizer

/-!
# Auxiliary lemmas for hyperplane cuts

Lemmas used in the localization argument of `Gaussian.CarberyWright` (the Kannan–Lovász–Simonovits
needle decomposition): integrability of continuous functions against measures supported in a
compact set, the normalized restriction `normRestrict` of a measure to a set and its preservation
of the class `Admissible`, and the decomposition of a probability measure into the two normalized
restrictions to sets that cover the space and meet in a null set.
-/

namespace Gaussian
section
namespace CarberyWright

open _root_.MeasureTheory Pointwise

noncomputable section

/-- A continuous function is integrable against a finite measure supported in a compact set. -/
theorem integrable_of_continuous_of_compact {n : ℕ} {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    {g : (Fin n → ℝ) → ℝ} (hg : Continuous g) {ν : Measure (Fin n → ℝ)} [IsFiniteMeasure ν]
    (hKν : ν (K)ᶜ = 0) : Integrable g ν := by
  have h1 : IntegrableOn g K ν := hg.continuousOn.integrableOn_compact hK
  have h2 : ν.restrict K = ν := Measure.restrict_eq_self_of_ae_mem (by
    show K ∈ ae ν
    exact mem_ae_iff.mpr hKν)
  rwa [IntegrableOn, h2] at h1

/-- The normalized restriction of `ν` to `H`. -/
def normRestrict {n : ℕ} (ν : Measure (Fin n → ℝ)) (H : Set (Fin n → ℝ)) : Measure (Fin n → ℝ) :=
  (ν H)⁻¹ • ν.restrict H

theorem normRestrict_isProbabilityMeasure {n : ℕ} {ν : Measure (Fin n → ℝ)} {H : Set (Fin n → ℝ)}
    (h0 : ν H ≠ 0) (htop : ν H ≠ ⊤) :
    IsProbabilityMeasure (normRestrict ν H) := by
  refine ⟨?_⟩
  simp only [normRestrict, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, smul_eq_mul]
  exact ENNReal.inv_mul_cancel h0 htop

/-- If `ν` is `Admissible K g c`, `H` is closed and convex with `0 < ν H`, and
`∫_H (g - c) dν ≥ 0`, then the normalized restriction of `ν` to `H` is again admissible. -/
theorem normRestrict_admissible {n : ℕ} {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    {g : (Fin n → ℝ) → ℝ} (hg : Continuous g) {c : ℝ} {ν : Measure (Fin n → ℝ)}
    (hν : Admissible K g c ν) {H : Set (Fin n → ℝ)} (hHc : IsClosed H) (hHv : Convex ℝ H)
    (hpos : 0 < ν H) (hint : 0 ≤ ∫ x in H, (g x - c) ∂ν) :
    Admissible K g c (normRestrict ν H) := by
  obtain ⟨hprob, hKν, hlc, hcg⟩ := hν
  have hHm : MeasurableSet H := hHc.measurableSet
  have htop : ν H ≠ ⊤ := measure_ne_top ν H
  have h0 : ν H ≠ 0 := hpos.ne'
  refine ⟨normRestrict_isProbabilityMeasure h0 htop, ?_, ?_, ?_⟩
  · simp only [normRestrict, Measure.smul_apply, smul_eq_mul]
    rw [Measure.restrict_apply (hK.isClosed.measurableSet.compl)]
    have : ν ((K)ᶜ ∩ H) = 0 := measure_mono_null Set.inter_subset_left hKν
    simp [this]
  · exact (hlc.restrict_closed_convex hHv hHc).smul (ENNReal.inv_ne_zero.mpr htop)
      (ENNReal.inv_ne_top.mpr h0)
  · have hgi : Integrable g ν := integrable_of_continuous_of_compact hK hg hKν
    have hm : 0 < (ν H).toReal := ENNReal.toReal_pos h0 htop
    have h1 : ∫ x, g x ∂(normRestrict ν H) = (ν H).toReal⁻¹ * ∫ x in H, g x ∂ν := by
      simp only [normRestrict, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    have h2 : ∫ x in H, (g x - c) ∂ν = (∫ x in H, g x ∂ν) - c * (ν H).toReal := by
      rw [integral_sub hgi.integrableOn (integrable_const c).integrableOn, setIntegral_const]
      simp [measureReal_def, mul_comm]
    rw [h1]
    have h3 : c * (ν H).toReal ≤ ∫ x in H, g x ∂ν := by linarith
    rw [← div_eq_inv_mul, le_div_iff₀ hm]
    linarith

theorem ofReal_toReal_smul_normRestrict {n : ℕ} (ν : Measure (Fin n → ℝ)) [IsFiniteMeasure ν]
    {H : Set (Fin n → ℝ)} (h0 : ν H ≠ 0) :
    ENNReal.ofReal (ν H).toReal • normRestrict ν H = ν.restrict H := by
  have htop : ν H ≠ ⊤ := measure_ne_top ν H
  rw [ENNReal.ofReal_toReal htop, normRestrict, smul_smul, ENNReal.mul_inv_cancel h0 htop, one_smul]

/-- Splitting a probability measure along two sets: if `H₁ ∪ H₂` is the whole space,
`ν (H₁ ∩ H₂) = 0` and both sets have positive mass, then `t = ν H₁` lies in `(0, 1)` and
`ν = t • normRestrict ν H₁ + (1 - t) • normRestrict ν H₂`. -/
theorem split_eq {n : ℕ} {ν : Measure (Fin n → ℝ)} [IsProbabilityMeasure ν]
    {H₁ H₂ : Set (Fin n → ℝ)} (h₂ : MeasurableSet H₂) (hu : H₁ ∪ H₂ = Set.univ)
    (hnull : ν (H₁ ∩ H₂) = 0) (hp₁ : 0 < ν H₁) (hp₂ : 0 < ν H₂) :
    0 < (ν H₁).toReal ∧ (ν H₁).toReal < 1 ∧
      ν = ENNReal.ofReal (ν H₁).toReal • normRestrict ν H₁ +
        ENNReal.ofReal (1 - (ν H₁).toReal) • normRestrict ν H₂ := by
  have ht₁ : ν H₁ ≠ ⊤ := measure_ne_top ν H₁
  have ht₂ : ν H₂ ≠ ⊤ := measure_ne_top ν H₂
  have hsum : ν H₁ + ν H₂ = 1 := by
    have := measure_union_add_inter (μ := ν) H₁ h₂
    rw [hu, hnull] at this
    have h2 : (1 : ENNReal) = ν H₁ + ν H₂ := by simpa using this
    exact h2.symm
  have hsum' : (ν H₁).toReal + (ν H₂).toReal = 1 := by
    have := congrArg ENNReal.toReal hsum
    rwa [ENNReal.toReal_add ht₁ ht₂, ENNReal.toReal_one] at this
  have hp₁' : 0 < (ν H₁).toReal := ENNReal.toReal_pos hp₁.ne' ht₁
  have hp₂' : 0 < (ν H₂).toReal := ENNReal.toReal_pos hp₂.ne' ht₂
  refine ⟨hp₁', by linarith, ?_⟩
  have e : 1 - (ν H₁).toReal = (ν H₂).toReal := by linarith
  rw [e, ofReal_toReal_smul_normRestrict ν hp₁.ne', ofReal_toReal_smul_normRestrict ν hp₂.ne']
  have := Measure.restrict_union_add_inter (μ := ν) H₁ h₂
  rw [hu, Measure.restrict_univ, Measure.restrict_eq_zero.mpr hnull, add_zero] at this
  exact this

theorem normRestrict_apply_eq_zero {n : ℕ} {ν : Measure (Fin n → ℝ)} {H A : Set (Fin n → ℝ)}
    (hA : MeasurableSet A) (h : ν (A ∩ H) = 0) : normRestrict ν H A = 0 := by
  simp [normRestrict, Measure.restrict_apply hA, h]

end

end CarberyWright
end
end Gaussian
