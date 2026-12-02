import Gaussian.RobustBorell.Sets.UniformFacts
import Gaussian.NoiseStability.MeasureFacts

/-!
# The large-scale case of the robust Borell inequality for sets

When `1 ≤ C * X^q`, the bound `γ(A △ H) ≤ C * X^q` is trivial: every set of measure `1/2` is
within `1` of the coordinate halfspace `{x₀ ≥ 0}`, which has measure `1/2`
(`exists_halfspace_bound_largeScale`). In dimension `0` no set has measure `1/2`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

namespace BorellTexUniform

/-- In dimension `0` no set has Gaussian measure `1/2`. -/
lemma false_of_mean_half_zero_dim
    (A : Set (Fin 0 → ℝ))
    (hμ : gaussianMeasure' 0 A = (1 / 2 : ℝ)) :
    False := by
  classical
  have : gaussianMeasure' 0 (A := A) = 0 ∨ gaussianMeasure' 0 (A := A) = 1 := by
    have hA' : A = (∅ : Set (Fin 0 → ℝ)) ∨ A = Set.univ := by
      let x0 : Fin 0 → ℝ := fun i => (0 : ℝ)
      have hxuniq : ∀ x : Fin 0 → ℝ, x = x0 := by
        intro x
        funext i
        exact Fin.elim0 i
      by_cases hx0 : x0 ∈ A
      · right
        ext x
        have hx : x = x0 := hxuniq x
        simp [hx, hx0]
      · left
        ext x
        have hx : x = x0 := hxuniq x
        simp [hx, hx0]
    rcases hA' with hA' | hA'
    · left
      simpa [hA'] using (gaussianMeasure'_empty (n := 0))
    · right
      simpa [hA'] using (gaussianMeasure'_univ (n := 0))
  rcases this with h0 | h1
  · simp [h0] at hμ
  · simp [h1] at hμ

/-- The coordinate halfspace `{x₀ ≥ 0}` in `ℝⁿ⁺¹` has Gaussian measure `1/2`. -/
lemma coordinate_halfspace_mean_half
    (n : ℕ) :
    ∃ a : Fin (n + 1) → ℝ, ∃ b : ℝ,
      gaussianMeasure' (n + 1)
          {x : Fin (n + 1) → ℝ | ∑ i : Fin (n + 1), a i * x i ≥ b} =
        (1 / 2 : ℝ) := by
  classical
  let a0 : Fin (n + 1) → ℝ := Pi.single 0 (1 : ℝ)
  let b0 : ℝ := 0
  have hμH0 :
      gaussianMeasure' (n + 1)
          {x : Fin (n + 1) → ℝ | ∑ i : Fin (n + 1), a0 i * x i ≥ b0} =
        (1 / 2 : ℝ) := by
    have hσ_pos : 0 < ∑ i : Fin (n + 1), (a0 i) ^ 2 := by
      have hterm : (0 : ℝ) < (a0 0) ^ 2 := by
        simp [a0]
      have hle : (a0 0) ^ 2 ≤ ∑ i : Fin (n + 1), (a0 i) ^ 2 := by
        classical
        have hmem : (0 : Fin (n + 1)) ∈ (Finset.univ : Finset (Fin (n + 1))) := by
          simp
        simpa using
          (Finset.single_le_sum (s := (Finset.univ : Finset (Fin (n + 1))))
            (f := fun i : Fin (n + 1) => (a0 i) ^ 2)
            (fun i _ => sq_nonneg (a0 i)) hmem)
      exact lt_of_lt_of_le hterm hle
    have hlin :
        ({x : Fin (n + 1) → ℝ |
            GaussianHalfspace.linearForm (n := n + 1) a0 x ≥ b0} :
          Set (Fin (n + 1) → ℝ)) =
          {x : Fin (n + 1) → ℝ | ∑ i : Fin (n + 1), a0 i * x i ≥ b0} := by
      ext x
      simp [GaussianHalfspace.linearForm]
    have hmeas :=
      GaussianHalfspace.gaussianMeasure'_halfspace_linearForm (n := n + 1)
        (a := a0) (b := b0) hσ_pos
    have hμ' :
        gaussianMeasure' (n + 1)
            {x : Fin (n + 1) → ℝ |
              GaussianHalfspace.linearForm (n := n + 1) a0 x ≥ b0} =
          (1 / 2 : ℝ) := by
      calc
        gaussianMeasure' (n + 1)
            {x : Fin (n + 1) → ℝ |
              GaussianHalfspace.linearForm (n := n + 1) a0 x ≥ b0}
            =
          (1 : ℝ) - stdNormalCDF (b0 / GaussianHalfspace.sigma (n := n + 1) a0) := by
            simpa using hmeas
        _ = (1 / 2 : ℝ) := by
            simp [b0, stdNormalCDF_zero]
            norm_num
    simpa [hlin] using hμ'
  refine ⟨a0, b0, hμH0⟩

/-- If `1 ≤ C * X^q` and `γ(A) = 1/2`, there is a halfspace `H` with `γ(H) = 1/2` and
`γ(A △ H) ≤ C * X^q`. -/
theorem exists_halfspace_bound_largeScale
    (C X q : ℝ)
    (hC_le : 1 ≤ C * X ^ q)
    {n : ℕ} {A : Set (Fin n → ℝ)}
    (hμ : gaussianMeasure' n A = (1 / 2 : ℝ)) :
    ∃ a : Fin n → ℝ, ∃ b : ℝ,
      gaussianMeasure' n {x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b} = (1 / 2 : ℝ) ∧
      gaussianMeasure' n
          (symmDiff A {x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b}) ≤
        C * X ^ q := by
  cases n with
  | zero =>
      exfalso
      exact false_of_mean_half_zero_dim (A := A) hμ
  | succ n' =>
      rcases coordinate_halfspace_mean_half n' with ⟨a0, b0, hμH0⟩
      refine ⟨a0, b0, hμH0, ?_⟩
      have hsymmDiff_le_one :
          gaussianMeasure' (n' + 1)
              (symmDiff A {x : Fin (n' + 1) → ℝ | ∑ i : Fin (n' + 1), a0 i * x i ≥ b0}) ≤
            1 :=
        gaussianMeasure'_le_one (n := n' + 1) _
      exact le_trans hsymmDiff_le_one hC_le

end BorellTexUniform

end

end Gaussian.RobustBorell
