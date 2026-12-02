import Gaussian.Borell.Crossing
import Gaussian.NoiseStability.BorellDefs

/-!
# Gaussian halfspaces: strict vs non-strict thresholds

For a nonzero `a`, the hyperplane `{⟨a,x⟩ = b}` has Gaussian measure `0`, so the strict
halfspace `{⟨a,x⟩ > b}` and the non-strict halfspace `{⟨a,x⟩ ≥ b}` differ by a null set. This
file proves this for `gaussianMeasure'`, together with the triangle inequality for the Gaussian
measure of symmetric differences, and deduces
`γⁿ(A △ {⟨a,x⟩ ≥ b}) ≤ γⁿ(A △ {⟨a,x⟩ > b})` for every set `A`.
-/

namespace Gaussian

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

local notation3 "Rn(" n ")" => (Fin n → ℝ)

/-- Triangle inequality for `gaussianMeasure'` of symmetric difference. -/
lemma gaussianMeasure'_symmDiff_le_add
    (A B C : Set (Rn(n))) :
    gaussianMeasure' n (symmDiff A C) ≤
      gaussianMeasure' n (symmDiff A B) + gaussianMeasure' n (symmDiff B C) := by
  classical
  let γn : MeasureTheory.Measure (Rn(n)) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have hle :
      γn (symmDiff A C) ≤ γn (symmDiff A B) + γn (symmDiff B C) :=
    MeasureTheory.measure_symmDiff_le A B C
  have hAC_ne : γn (symmDiff A C) ≠ ⊤ := by
    simp [γn]
  have hAB_ne : γn (symmDiff A B) ≠ ⊤ := by
    simp [γn]
  have hBC_ne : γn (symmDiff B C) ≠ ⊤ := by
    simp [γn]
  have hsum_ne : γn (symmDiff A B) + γn (symmDiff B C) ≠ ⊤ := by
    exact ENNReal.add_ne_top.2 ⟨hAB_ne, hBC_ne⟩
  have htoReal :
      (γn (symmDiff A C)).toReal ≤
        (γn (symmDiff A B) + γn (symmDiff B C)).toReal :=
    (ENNReal.toReal_le_toReal hAC_ne hsum_ne).2 hle
  simpa [gaussianMeasure', γn, ENNReal.toReal_add, hAB_ne, hBC_ne, add_comm, add_left_comm,
    add_assoc] using htoReal

/-- The strict halfspace `{x | ⟨a,x⟩ > b}`. -/
def strictHalfspace (a : Fin n → ℝ) (b : ℝ) : Set (Rn(n)) :=
  {x : Rn(n) | (∑ i : Fin n, a i * x i) > b}

/-- The non-strict halfspace `{x | ⟨a,x⟩ ≥ b}`. -/
def nonStrictHalfspace (a : Fin n → ℝ) (b : ℝ) : Set (Rn(n)) :=
  {x : Rn(n) | (∑ i : Fin n, a i * x i) ≥ b}

/-- The symmetric difference of the strict and non-strict halfspaces lies in the hyperplane
`{⟨a,x⟩ = b}`. -/
lemma symmDiff_strictHalfspace_nonStrictHalfspace_subset_hyperplane
    (a : Fin n → ℝ) (b : ℝ) :
    symmDiff (strictHalfspace (n := n) a b) (nonStrictHalfspace (n := n) a b) ⊆
      {x : Rn(n) | (∑ i : Fin n, a i * x i) = b} := by
  classical
  intro x hx
  simp only [Set.mem_ofPred_eq]
  rcases hx with ⟨hxS, hxNS⟩ | ⟨hxNS, hxS⟩
  · -- strict holds, non-strict does not: impossible
    have : ¬ (∑ i : Fin n, a i * x i ≥ b) := by simpa [nonStrictHalfspace] using hxNS
    have : (∑ i : Fin n, a i * x i) < b := lt_of_not_ge this
    have : (∑ i : Fin n, a i * x i) > b := by simpa [strictHalfspace] using hxS
    linarith
  · -- non-strict holds, strict does not: must be equality
    have hge : (∑ i : Fin n, a i * x i) ≥ b := by simpa [nonStrictHalfspace] using hxNS
    have hngt : ¬ (∑ i : Fin n, a i * x i) > b := by simpa [strictHalfspace] using hxS
    have hle : (∑ i : Fin n, a i * x i) ≤ b := by
      exact le_of_not_gt hngt
    linarith

/-- For `a ≠ 0`, the strict and non-strict halfspaces differ by a Gaussian-null set. -/
lemma gaussianMeasure'_symmDiff_strictHalfspace_nonStrictHalfspace_eq_zero
    (a : Fin n → ℝ) (b : ℝ) (ha : a ≠ 0) :
    gaussianMeasure' n
        (symmDiff (strictHalfspace (n := n) a b) (nonStrictHalfspace (n := n) a b)) = 0 := by
  classical
  have hsub :=
    symmDiff_strictHalfspace_nonStrictHalfspace_subset_hyperplane (n := n) a b
  have hnull : gaussianMeasure' n {x : Rn(n) | ∑ i : Fin n, a i * x i = b} = 0 := by
    -- `hyperplane_gaussianMeasure_zero` is stated for the alias `gaussianMeasure`.
    simpa [gaussianMeasure] using hyperplane_gaussianMeasure_zero n a b ha
  have hle :
      gaussianMeasure' n
          (symmDiff (strictHalfspace (n := n) a b) (nonStrictHalfspace (n := n) a b)) ≤
        gaussianMeasure' n {x : Rn(n) | ∑ i : Fin n, a i * x i = b} := by
    -- monotonicity of measure
    simp only [gaussianMeasure']
    apply ENNReal.toReal_mono
    · exact measure_ne_top _ _
    · exact MeasureTheory.measure_mono hsub
  have hnonneg :
      0 ≤ gaussianMeasure' n
          (symmDiff (strictHalfspace (n := n) a b) (nonStrictHalfspace (n := n) a b)) := by
    simp [gaussianMeasure']
  linarith [hle, hnull]

/-- For `a ≠ 0` and any set `A`, `γⁿ(A △ {⟨a,x⟩ ≥ b}) ≤ γⁿ(A △ {⟨a,x⟩ > b})`. -/
lemma gaussianMeasure'_symmDiff_le_of_symmDiff_strictHalfspace_nonStrictHalfspace_eq_zero
    (A : Set (Rn(n))) (a : Fin n → ℝ) (b : ℝ) (ha : a ≠ 0) :
    gaussianMeasure' n (symmDiff A (nonStrictHalfspace (n := n) a b)) ≤
      gaussianMeasure' n (symmDiff A (strictHalfspace (n := n) a b)) := by
  have htri :=
    gaussianMeasure'_symmDiff_le_add (n := n) A (strictHalfspace (n := n) a b) (nonStrictHalfspace (n := n) a b)
  have h0 :
      gaussianMeasure' n
          (symmDiff (strictHalfspace (n := n) a b) (nonStrictHalfspace (n := n) a b)) = 0 :=
    gaussianMeasure'_symmDiff_strictHalfspace_nonStrictHalfspace_eq_zero (n := n) a b ha
  linarith [htri, h0]

end

end Gaussian
