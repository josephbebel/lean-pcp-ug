import Mathlib.Algebra.Order.Star.Real
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# Rotations of a pair of independent standard Gaussians

For independent `X, Z ~ N(0,1)` and `ρ² ≤ 1`, the combination `ρX + √(1-ρ²)Z` is again
`N(0,1)`. This is the one-dimensional fact behind the Gaussian noise operator.
-/

namespace Gaussian
open _root_.MeasureTheory

/-- For independent `X, Z ~ N(0,1)` and `ρ² ≤ 1`, `ρX + √(1-ρ²)Z ~ N(0,1)`: it is the sum of
independent centred Gaussians with variances `ρ²` and `1 - ρ²`. Stated as the pushforward of
`N(0,1) ⊗ N(0,1)` under `(x, z) ↦ ρx + √(1-ρ²)z`. -/
lemma gaussianReal_linear_combination (ρ : ℝ) (hρ_sq : ρ^2 ≤ 1) :
    let γ := ProbabilityTheory.gaussianReal 0 1
    let L : ℝ × ℝ → ℝ := fun xz => ρ * xz.1 + Real.sqrt (1 - ρ^2) * xz.2
    (γ.prod γ).map L = γ := by
  intro γ L
  -- X = ρ * π₁ and Y = √(1-ρ²) * π₂ are independent under product measure
  let X : ℝ × ℝ → ℝ := fun xz => ρ * xz.1
  let Y : ℝ × ℝ → ℝ := fun xz => Real.sqrt (1 - ρ^2) * xz.2
  have hL : L = X + Y := by ext xz; simp only [L, X, Y, Pi.add_apply]
  rw [hL]
  -- independence from the product structure of `γ.prod γ`
  have hX_meas : Measurable X := measurable_const.mul measurable_fst
  have hY_meas : Measurable Y := measurable_const.mul measurable_snd
  have hXY : ProbabilityTheory.IndepFun X Y (γ.prod γ) := by
    rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t hs ht
    -- X ⁻¹' s ∩ Y ⁻¹' t = {(a,b) | ρa ∈ s ∧ √(1-ρ²)b ∈ t}
    have h1 : X ⁻¹' s ∩ Y ⁻¹' t = ((fun x => ρ * x) ⁻¹' s) ×ˢ ((fun z => Real.sqrt (1 - ρ^2) * z) ⁻¹' t) := by
      ext ⟨a, b⟩
      simp only [X, Y, Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod]
    -- X ⁻¹' s = s' × univ for some s'
    have hX_preimg : X ⁻¹' s = ((fun x => ρ * x) ⁻¹' s) ×ˢ Set.univ := by
      ext ⟨a, b⟩; simp only [X, Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true]
    -- Y ⁻¹' t = univ × t' for some t'
    have hY_preimg : Y ⁻¹' t = Set.univ ×ˢ ((fun z => Real.sqrt (1 - ρ^2) * z) ⁻¹' t) := by
      ext ⟨a, b⟩; simp only [Y, Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and]
    -- Measure of X ⁻¹' s under product measure
    have hX_meas_eq : (γ.prod γ) (X ⁻¹' s) = γ ((fun x => ρ * x) ⁻¹' s) := by
      rw [hX_preimg, MeasureTheory.Measure.prod_prod]
      simp only [MeasureTheory.measure_univ, mul_one]
    -- Measure of Y ⁻¹' t under product measure
    have hY_meas_eq : (γ.prod γ) (Y ⁻¹' t) = γ ((fun z => Real.sqrt (1 - ρ^2) * z) ⁻¹' t) := by
      rw [hY_preimg, MeasureTheory.Measure.prod_prod]
      simp only [MeasureTheory.measure_univ, one_mul]
    rw [h1, MeasureTheory.Measure.prod_prod, hX_meas_eq, hY_meas_eq]
  -- the laws of `X` and `Y`
  have hX_dist : (γ.prod γ).map X = ProbabilityTheory.gaussianReal 0 ⟨ρ^2, sq_nonneg _⟩ := by
    have h1 : (γ.prod γ).map Prod.fst = γ := MeasureTheory.Measure.fst_prod
    calc (γ.prod γ).map X
        = (γ.prod γ).map ((fun x => ρ * x) ∘ Prod.fst) := rfl
      _ = ((γ.prod γ).map Prod.fst).map (fun x => ρ * x) :=
          (MeasureTheory.Measure.map_map (measurable_const.mul measurable_id) measurable_fst).symm
      _ = γ.map (fun x => ρ * x) := by rw [h1]
      _ = ProbabilityTheory.gaussianReal 0 (NNReal.mk (ρ ^ 2) (sq_nonneg _)) := by
          rw [ProbabilityTheory.gaussianReal_map_const_mul]
          simp only [mul_zero, mul_one]
      _ = ProbabilityTheory.gaussianReal 0 ⟨ρ^2, sq_nonneg _⟩ := by rfl
  have hY_dist : (γ.prod γ).map Y = ProbabilityTheory.gaussianReal 0 ⟨1 - ρ^2, by linarith⟩ := by
    have h1 : (γ.prod γ).map Prod.snd = γ := MeasureTheory.Measure.snd_prod
    calc (γ.prod γ).map Y
        = (γ.prod γ).map ((fun z => Real.sqrt (1 - ρ^2) * z) ∘ Prod.snd) := rfl
      _ = ((γ.prod γ).map Prod.snd).map (fun z => Real.sqrt (1 - ρ^2) * z) :=
          (MeasureTheory.Measure.map_map (measurable_const.mul measurable_id) measurable_snd).symm
      _ = γ.map (fun z => Real.sqrt (1 - ρ^2) * z) := by rw [h1]
      _ = ProbabilityTheory.gaussianReal 0 (NNReal.mk ((Real.sqrt (1 - ρ ^ 2)) ^ 2) (sq_nonneg _)) := by
          rw [ProbabilityTheory.gaussianReal_map_const_mul]
          simp only [mul_zero, mul_one]
      _ = ProbabilityTheory.gaussianReal 0 ⟨(Real.sqrt (1 - ρ^2))^2, sq_nonneg _⟩ := by rfl
      _ = ProbabilityTheory.gaussianReal 0 ⟨1 - ρ^2, by linarith⟩ := by
          congr 1
          ext
          exact Real.sq_sqrt (by linarith : 0 ≤ 1 - ρ ^ 2)
  -- sum of independent Gaussians
  have h := ProbabilityTheory.gaussianReal_add_gaussianReal_of_indepFun hXY
    ⟨hX_meas.aemeasurable, hX_dist⟩ ⟨hY_meas.aemeasurable, hY_dist⟩
  convert h using 2
  · ring
  · ext
    change (1 : ℝ) = ρ ^ 2 + (1 - ρ ^ 2)
    ring_nf
end Gaussian
