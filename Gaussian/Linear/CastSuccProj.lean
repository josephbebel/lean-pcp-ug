import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# Marginal of the product Gaussian on the first `m` coordinates

Dropping the last coordinate (`x ↦ x ∘ Fin.castSucc`) maps the standard Gaussian on
`Fin (m+1) → ℝ` to the standard Gaussian on `Fin m → ℝ`.
-/

namespace Gaussian
/-- Dropping the last coordinate (`x ↦ x ∘ Fin.castSucc`) maps the standard Gaussian measure on
`Fin (m+1) → ℝ` to the standard Gaussian measure on `Fin m → ℝ`: the marginal of a product
measure on a set of coordinates is the product of the factors on those coordinates. -/
lemma gaussianPi_map_castSucc_proj (m : ℕ) :
    let γn := MeasureTheory.Measure.pi (fun _ : Fin (m + 1) => ProbabilityTheory.gaussianReal 0 1)
    let γm := MeasureTheory.Measure.pi (fun _ : Fin m => ProbabilityTheory.gaussianReal 0 1)
    let proj : (Fin (m + 1) → ℝ) → (Fin m → ℝ) := fun x j => x (Fin.castSucc j)
    γn.map proj = γm := by
  intro γn γm proj
  -- Two product measures agree if they agree on boxes (`Measure.pi_eq`).
  have h_meas_proj : Measurable proj := Measurable.of_eval (fun j => measurable_pi_apply _)
  refine (MeasureTheory.Measure.pi_eq (fun s hs => ?_)).symm
  rw [MeasureTheory.Measure.map_apply h_meas_proj (MeasurableSet.univ_pi hs)]
  -- proj⁻¹'(∏_j s_j) = {x | ∀ j, x (castSucc j) ∈ s_j}
  have h_preimg : proj ⁻¹' (Set.pi Set.univ s) = Set.pi Set.univ (fun i : Fin (m + 1) =>
      if h : i.val < m then s ⟨i.val, h⟩ else Set.univ) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, proj]
    constructor
    · intro hx i
      split_ifs with hi
      · -- `i = castSucc ⟨i, hi⟩`
        have heq : i = Fin.castSucc ⟨i.val, hi⟩ := by
          apply Fin.ext; exact (Fin.val_castSucc ⟨i.val, hi⟩).symm
        have hval : x i = x (Fin.castSucc ⟨i.val, hi⟩) := congr_arg x heq
        rw [hval]
        exact hx ⟨i.val, hi⟩
      · exact Set.mem_univ _
    · intro hx j
      have hj : (Fin.castSucc j).val < m := Fin.castSucc_lt_last j
      have := hx (Fin.castSucc j)
      simp only [hj, ↓reduceDIte] at this
      simp only [Fin.val_castSucc] at this
      exact this
  rw [h_preimg, MeasureTheory.Measure.pi_pi]
  -- ∏_{i : Fin(m+1)} μ_i (conditional set) = ∏_{j : Fin m} μ (s j)
  rw [Fin.prod_univ_castSucc]
  -- The last term (i = last m) contributes measure_univ = 1
  have h_last : ¬ (Fin.last m).val < m := by simp [Fin.val_last]
  simp only [Fin.val_castSucc, Fin.is_lt, dite_true, h_last, dite_false]
  have : MeasureTheory.IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 1) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 1
  rw [MeasureTheory.measure_univ, mul_one]
end Gaussian
