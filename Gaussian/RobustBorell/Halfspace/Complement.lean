import Gaussian.RobustBorell.TimeReversal.HalfspaceNormalize
import Gaussian.Borell.Crossing
import Gaussian.NoiseStability.BorellDefs

/-!
# Complements of half-spaces up to a null boundary

Complementing a half-space changes `≥` to `<`. This file proves that `(halfspaceSet w c)ᶜ`
differs from `halfspaceSet (-w) (-c)` only on the hyperplane `{y | ⟨w,y⟩ = c}`, which is
Gaussian-null for `w ≠ 0`. The epigraph argument uses this to flip the sign of the head
coefficient without changing the set up to null sets.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

lemma halfspaceSet_compl_symmDiff_neg_normal_subset_hyperplane
    (w : Fin n → ℝ) (c : ℝ) :
    symmDiff (Set.compl (halfspaceSet (n := n) w c)) (halfspaceSet (n := n) (-w) (-c)) ⊆
      {y : Fin n → ℝ | ∑ i : Fin n, w i * y i = c} := by
  classical
  intro y hy
  simp only [Set.mem_ofPred_eq]
  have sum_neg : (∑ i : Fin n, (-w i) * y i) = - (∑ i : Fin n, w i * y i) := by
    simp [Finset.sum_neg_distrib]
  rcases hy with ⟨hy, hyne⟩ | ⟨hy, hyne⟩
  · -- `y ∈ H(w,c)ᶜ` and `y ∉ H(-w,-c)` give `⟨w,y⟩ < c` and `⟨w,y⟩ > c`
    simp only [halfspaceSet] at hy
    have hlt : ∑ i : Fin n, w i * y i < c := lt_of_not_ge hy
    simp only [halfspaceSet, Set.mem_ofPred_eq] at hyne
    have hgt : ∑ i : Fin n, w i * y i > c := by
      have : ¬ (- (∑ i : Fin n, w i * y i) ≥ -c) := by simpa [sum_neg] using hyne
      linarith [lt_of_not_ge this]
    linarith
  · -- `y ∈ H(-w,-c)` and `y ∉ H(w,c)ᶜ` give `⟨w,y⟩ ≤ c` and `⟨w,y⟩ ≥ c`
    simp only [halfspaceSet, Set.mem_ofPred_eq] at hy
    have hle : ∑ i : Fin n, w i * y i ≤ c := by
      have : - (∑ i : Fin n, w i * y i) ≥ -c := by simpa [sum_neg] using hy
      linarith
    have hge : ∑ i : Fin n, w i * y i ≥ c := by
      have : y ∈ halfspaceSet w c := Set.notMem_compl_iff.mp hyne
      simp only [halfspaceSet] at this
      exact this
    linarith

lemma gaussianMeasure'_symmDiff_compl_halfspaceSet_eq_zero_of_ne_zero
    (w : Fin n → ℝ) (c : ℝ) (hw : w ≠ 0) :
    gaussianMeasure' n
        (symmDiff (Set.compl (halfspaceSet (n := n) w c)) (halfspaceSet (n := n) (-w) (-c))) = 0 := by
  classical
  -- the symmetric difference lies in the hyperplane, which is null
  have hsub := halfspaceSet_compl_symmDiff_neg_normal_subset_hyperplane (n := n) w c
  have hnull : gaussianMeasure' n {y : Fin n → ℝ | ∑ i : Fin n, w i * y i = c} = 0 :=
    hyperplane_gaussianMeasure_zero n w c hw
  have hle : gaussianMeasure' n
        (symmDiff (Set.compl (halfspaceSet (n := n) w c)) (halfspaceSet (n := n) (-w) (-c))) ≤
      gaussianMeasure' n {y : Fin n → ℝ | ∑ i : Fin n, w i * y i = c} := by
    simp only [gaussianMeasure']
    apply ENNReal.toReal_mono
    · exact measure_ne_top _ _
    · exact MeasureTheory.measure_mono hsub
  have hnonneg :
      0 ≤ gaussianMeasure' n
        (symmDiff (Set.compl (halfspaceSet (n := n) w c)) (halfspaceSet (n := n) (-w) (-c))) := by
    simp only [gaussianMeasure']
    exact ENNReal.toReal_nonneg
  linarith [hle, hnull]

end

end Gaussian.RobustBorell
