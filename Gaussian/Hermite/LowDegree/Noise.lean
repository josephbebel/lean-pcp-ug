import Gaussian.Hermite.LowDegree.Projection
open Finset

/-!
# Truncated Ornstein–Uhlenbeck operator on degrees ≤ d

The truncated noise operator `lowDegreeNoiseOpL2 ρ d` on `L²(γⁿ)` multiplies the Hermite
coefficient at `α` by `ρ^{|α|}` for `|α| ≤ d` and discards the coefficients of higher degree.
This file proves:

* `eq_of_forall_inner_hermiteL2_eq`: elements of `L²(γⁿ)` with the same Hermite coefficients
  are equal;
* the truncated operator commutes with the low-degree projection `lowDegreeProjL2 d`, and the
  projection fixes its image;
* `inner_lowDegreeProjL2_lowDegreeNoiseOpL2`:
  `⟪proj F, T F⟫ = ∑_{|α| ≤ d} ρ^{|α|} ⟪H_α, F⟫²`.
-/

namespace Gaussian
namespace Hermite

open scoped BigOperators InnerProductSpace
open BigOperators Real MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

local notation3 "μg" => (gaussianPi n)

/-- The truncated Ornstein–Uhlenbeck operator on `L²(γⁿ)`: the coefficient at `α` is multiplied
by `ρ^{|α|}` when `|α| ≤ d` and set to `0` otherwise. It is another name for `lowDegreeDiagL2`. -/
noncomputable abbrev lowDegreeNoiseOpL2 (ρ : ℝ) (d : ℕ) :
    ((Fin n → ℝ) →₂[μg] ℝ) →ₗ[ℝ] ((Fin n → ℝ) →₂[μg] ℝ) :=
  lowDegreeDiagL2 (n := n) ρ d

/-! ### Extensionality via Hermite coefficients -/

lemma eq_of_forall_inner_hermiteL2_eq (F G : (Fin n → ℝ) →₂[μg] ℝ)
    (h : ∀ β : Fin n → ℕ, ⟪hermiteL2 (n := n) β, F⟫_ℝ = ⟪hermiteL2 (n := n) β, G⟫_ℝ) :
    F = G := by
  -- Use Parseval on `F - G`.
  have hcoeff0 : ∀ β : Fin n → ℕ, ⟪hermiteL2 (n := n) β, F - G⟫_ℝ = 0 := by
    intro β
    simp only [inner_sub_right, h β, sub_self]
  have htsum0 : (∑' β : Fin n → ℕ, ⟪hermiteL2 (n := n) β, F - G⟫_ℝ ^ 2) = 0 := by
    classical
    simp only [hcoeff0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, tsum_zero]
  have hparseval := hermiteL2_parseval_unconditional (n := n) (f := F - G)
  have hnormsq : ‖F - G‖ ^ 2 = 0 := by
    have : ‖F - G‖ ^ 2 = ∑' β : Fin n → ℕ, ⟪hermiteL2 (n := n) β, F - G⟫_ℝ ^ 2 := by
      simpa using hparseval.symm
    calc
      ‖F - G‖ ^ 2 = ∑' β : Fin n → ℕ, ⟪hermiteL2 (n := n) β, F - G⟫_ℝ ^ 2 := this
      _ = 0 := htsum0
  have hnorm : ‖F - G‖ = 0 := by
    exact eq_zero_of_pow_eq_zero (n := 2) hnormsq
  have hsub : F - G = 0 := by
    exact (norm_eq_zero.mp hnorm)
  exact sub_eq_zero.mp hsub

lemma inner_hermiteL2_lowDegreeNoiseOpL2_of_not_mem (ρ : ℝ) (d : ℕ)
    (F : (Fin n → ℝ) →₂[μg] ℝ) (β : Fin n → ℕ)
    (hβ : β ∉ lowDegreeMultiIndexFinset n d) :
    ⟪hermiteL2 (n := n) β, lowDegreeNoiseOpL2 (n := n) ρ d F⟫_ℝ = 0 := by
  classical
  set s : Finset (Fin n → ℕ) := lowDegreeMultiIndexFinset n d
  have hv : Orthonormal ℝ (hermiteL2 (n := n)) := hermiteL2_orthonormal (n := n)
  have hvite := (orthonormal_iff_ite (𝕜 := ℝ) (v := hermiteL2 (n := n))).1 hv
  have hne : ∀ α ∈ s, β ≠ α := by
    intro α hα hEq
    subst hEq
    exact hβ (by simpa [s] using hα)
  have hinner0 : ∀ α ∈ s, ⟪hermiteL2 (n := n) β, hermiteL2 (n := n) α⟫_ℝ = 0 := by
    intro α hα
    have hne' : β ≠ α := hne α hα
    simp only [hvite, hne', ↓reduceIte]
  -- Expand the finite sum defining `lowDegreeNoiseOpL2` and kill every term by orthogonality.
  simp only [lowDegreeNoiseOpL2, lowDegreeDiagL2, LinearMap.coe_mk, AddHom.coe_mk, inner_sum,
    inner_smul_right]
  refine Finset.sum_eq_zero ?_
  intro α hα
  simp only [hinner0 α hα, mul_zero]

/-- The low-degree projection fixes the image of the truncated noise operator. -/
lemma lowDegreeProjL2_lowDegreeNoiseOpL2 (ρ : ℝ) (d : ℕ) (F : (Fin n → ℝ) →₂[μg] ℝ) :
    lowDegreeProjL2 (n := n) d (lowDegreeNoiseOpL2 (n := n) ρ d F) =
      lowDegreeNoiseOpL2 (n := n) ρ d F := by
  classical
  refine eq_of_forall_inner_hermiteL2_eq (n := n) _ _ ?_
  intro β
  -- Compare coefficients against the orthonormal family `hermiteL2`.
  have hv : Orthonormal ℝ (hermiteL2 (n := n)) := hermiteL2_orthonormal (n := n)
  have hβ :=
    inner_hermiteL2_lowDegreeProjL2 (n := n) (d := d) (F := lowDegreeNoiseOpL2 (n := n) ρ d F) β
  by_cases hdeg : multiDegree (n := n) β ≤ d
  · -- On degrees ≤ d, the projection keeps the coefficient.
    simpa [hdeg] using hβ
  · -- On degrees `> d`, both the coefficient of `lowDegreeNoiseOpL2 ρ d F` and that of its
    -- projection are `0`.
    set s : Finset (Fin n → ℕ) := lowDegreeMultiIndexFinset n d
    have hnotmem : β ∉ s := by
      intro hmem
      have : multiDegree (n := n) β ≤ d :=
        multiDegree_le_of_mem_lowDegreeMultiIndexFinset (n := n) (d := d) (α := β) (by simpa [s] using hmem)
      exact hdeg this
    have hvite := (orthonormal_iff_ite (𝕜 := ℝ) (v := hermiteL2 (n := n))).1 hv
    have hne : ∀ α ∈ s, β ≠ α := by
      intro α hα hEq
      subst hEq
      exact hnotmem hα
    have hcoef :
        ⟪hermiteL2 (n := n) β, lowDegreeNoiseOpL2 (n := n) ρ d F⟫_ℝ = 0 := by
      exact inner_hermiteL2_lowDegreeNoiseOpL2_of_not_mem (n := n) (ρ := ρ) (d := d) (F := F)
        (β := β) (by simpa [s] using hnotmem)
    simpa [hdeg, hcoef] using hβ

/-- The truncated noise operator does not see the part of `F` above degree `d`:
`T (proj_{≤d} F) = T F`. -/
lemma lowDegreeNoiseOpL2_lowDegreeProjL2 (ρ : ℝ) (d : ℕ) (F : (Fin n → ℝ) →₂[μg] ℝ) :
    lowDegreeNoiseOpL2 (n := n) ρ d (lowDegreeProjL2 (n := n) d F) =
      lowDegreeNoiseOpL2 (n := n) ρ d F := by
  classical
  -- Compare Hermite coefficients.
  refine eq_of_forall_inner_hermiteL2_eq (n := n) _ _ ?_
  intro β
  set s : Finset (Fin n → ℕ) := lowDegreeMultiIndexFinset n d
  have hv : Orthonormal ℝ (hermiteL2 (n := n)) := hermiteL2_orthonormal (n := n)
  by_cases hdeg : multiDegree (n := n) β ≤ d
  · have hmem : β ∈ s := by
      simpa only using mem_lowDegreeMultiIndexFinset_of_multiDegree_le (n := n) (d := d) hdeg
    -- Expand both sides and pick out the β coefficient.
    simp only [lowDegreeNoiseOpL2, lowDegreeDiagL2, LinearMap.coe_mk, AddHom.coe_mk,
      hv.inner_right_sum _ hmem, inner_hermiteL2_lowDegreeProjL2 (n := n) (d := d) (F := F) β, hdeg,
      ↓reduceIte, s]
  · -- Both sides have 0 coefficient on `β` (outside the truncated range).
    have hvite := (orthonormal_iff_ite (𝕜 := ℝ) (v := hermiteL2 (n := n))).1 hv
    have hnotmem : β ∉ s := by
      intro hmem
      have : multiDegree (n := n) β ≤ d :=
        multiDegree_le_of_mem_lowDegreeMultiIndexFinset (n := n) (d := d) (α := β) (by simpa [s] using hmem)
      exact hdeg this
    have hne : ∀ α ∈ s, β ≠ α := by
      intro α hα hEq
      subst hEq
      exact hnotmem hα
    have h0 (X : (Fin n → ℝ) →₂[μg] ℝ) :
        ⟪hermiteL2 (n := n) β, lowDegreeNoiseOpL2 (n := n) ρ d X⟫_ℝ = 0 :=
      inner_hermiteL2_lowDegreeNoiseOpL2_of_not_mem (n := n) (ρ := ρ) (d := d) (F := X) (β := β)
        (by simpa [s] using hnotmem)
    simp only [h0 (lowDegreeProjL2 (n := n) d F), h0 F]

/-- `⟪proj_{≤d} F, T F⟫ = ∑_{|α| ≤ d} ρ^{|α|} ⟪H_α, F⟫²` for the truncated noise operator
`T = lowDegreeNoiseOpL2 ρ d`. -/
lemma inner_lowDegreeProjL2_lowDegreeNoiseOpL2 (ρ : ℝ) (d : ℕ) (F : (Fin n → ℝ) →₂[μg] ℝ) :
    ⟪lowDegreeProjL2 (n := n) d F, lowDegreeNoiseOpL2 (n := n) ρ d F⟫_ℝ =
      ∑ α ∈ lowDegreeMultiIndexFinset n d,
        (ρ ^ (multiDegree (n := n) α)) * (⟪hermiteL2 (n := n) α, F⟫_ℝ) ^ 2 := by
  classical
  set s : Finset (Fin n → ℕ) := lowDegreeMultiIndexFinset n d
  have hv : Orthonormal ℝ (hermiteL2 (n := n)) := hermiteL2_orthonormal (n := n)
  -- Expand both sides as orthonormal finite sums and use `hv.inner_sum`.
  simp only [lowDegreeProjL2, LinearMap.coe_mk, AddHom.coe_mk, lowDegreeNoiseOpL2, lowDegreeDiagL2,
    hv.inner_sum, ringHom_apply, mul_left_comm, pow_two, s]

end
end Hermite
end Gaussian
