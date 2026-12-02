import Slice.Fourier
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Slice.Profile.Identity
import Slice.Dictator.Extraction
import Slice.Influence.Sum
import Slice.Johnson.SpectralBounds
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Slice.Johnson.Spectrum
import Slice.Fourier.Parseval
open Slice Slice.Fourier Polynomial BigOperators Finset Probability.Finset

/-!
# Degree-weighted L² norm, energy and total influence

An Efron–Stein-type comparison on the slice: the degree-weighted L² norm
`∑_s s · ‖f^{=s}‖₂²` is within constant factors of the energy (`degree_weighted_vs_energy`) and
of the total influence (`efron_stein_slice`). The explicit formula `one_sub_eigenval` for
`1 - λ_s` and the bounds `eigen_weight_bounds` are the inputs.
-/

namespace Slice.Fourier
open Probability

/-- `1 - λ_s = (n s - s (s - 1)) / (r (n - r))` for the Johnson eigenvalue
`λ_s = eigenval n r s`. -/
lemma one_sub_eigenval (n r s : ℕ) :
       (1 : ℝ) - eigenval n r s =
         ((n * s - s * (s - 1) : ℝ) /
          ((r : ℝ) * (n - r : ℝ))) := by
       unfold eigenval lambdaDeg; ring

/-- For `0 < r < n` and `1 ≤ s ≤ maxDeg n r`, with `D = r (n - r)`:
`((n - maxDeg n r + 1) / D) · s ≤ 1 - λ_s ≤ (n / D) · s`. Both follow from
`1 - λ_s = s (n - s + 1) / D`. -/
lemma eigen_weight_bounds
    (hr : 0 < r) (hrn : r < n)
    {s : ℕ} (hs_pos : 1 ≤ s) (hs_deg : s ≤ maxDeg n r) :
    let denom := (r : ℝ) * (n - r : ℝ)
    ((n - maxDeg n r + 1 : ℝ) / denom) * (s : ℝ) ≤ 1 - eigenval n r s ∧
    1 - eigenval n r s ≤ ((n : ℝ) / denom) * (s : ℝ) := by
  simp only
  have denom_pos : (r : ℝ) * (n - r) > 0 := by
    apply mul_pos
    · exact Nat.cast_pos.mpr hr
    · have h1 : (n : ℝ) > (r : ℝ) := Nat.cast_lt.mpr hrn
      linarith
  have hs_le : (s : ℝ) ≤ maxDeg n r := Nat.cast_le.mpr hs_deg
  have hs_ge : (s : ℝ) ≥ 1 := Nat.one_le_cast.mpr hs_pos
  have s_nonneg : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  constructor
  · -- Lower bound: ((n - maxDeg + 1) / denom) * s ≤ 1 - λ_s
    rw [one_sub_eigenval, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (le_of_lt denom_pos)
    have h : (n : ℝ) * s - s * (s - 1) = s * (n - s + 1) := by ring
    rw [h]
    -- `n - s + 1 ≥ n - maxDeg + 1` since `s ≤ maxDeg`
    nlinarith [s_nonneg, hs_le]
  · -- Upper bound: 1 - λ_s ≤ (n / denom) * s
    rw [one_sub_eigenval]
    have h : (n : ℝ) / ((r : ℝ) * (n - r)) * s = (n * s) / ((r : ℝ) * (n - r)) := by ring
    rw [h]
    apply div_le_div_of_nonneg_right _ (le_of_lt denom_pos)
    -- `s (s - 1) ≥ 0`
    have h2 : (s : ℝ) * ((s : ℝ) - 1) ≥ 0 := by nlinarith [s_nonneg, hs_ge]
    linarith

/-- The degree-weighted L² norm `∑_{s ≤ maxDeg n r} s · ‖f^{=s}‖₂²`, where `f^{=s}` is the
projection `degreeProj s f` of `f` onto the degree-`s` component. -/
noncomputable def degree_weighted (f : Slice n r → ℝ) : ℝ :=
  ∑ s ∈ Finset.range (maxDeg n r + 1), (s : ℝ) * l2NormSq (degreeProj s f)

/-- For `0 < r < n`, there are `c, C > 0` with `c · energy f ≤ degree_weighted f ≤ C · energy f`.

The proof takes `c = 1/C₀` and `C = 1/c₀`, where `c₀ s ≤ 1 - λ_s ≤ C₀ s` are the bounds of
`eigen_weight_bounds`; these depend only on `n` and `r`, although the statement quantifies them
after `f`. It combines them with `energy_decomposition`,
`energy f = ∑_s (1 - λ_s) ‖f^{=s}‖₂²`. -/
lemma degree_weighted_vs_energy
    (hr : 0 < r) (hrn : r < n)
    (f : Slice n r → ℝ) :
    ∃ c C : ℝ, c > 0 ∧ C > 0 ∧
      c * energy f ≤ degree_weighted f ∧
      degree_weighted f ≤ C * energy f := by
  have denom_pos : (r : ℝ) * (n - r) > 0 := by
    apply mul_pos
    · exact Nat.cast_pos.mpr hr
    · have h1 : (n : ℝ) > (r : ℝ) := Nat.cast_lt.mpr hrn
      linarith
  let c₀ := (n - maxDeg n r + 1 : ℝ) / ((r : ℝ) * (n - r))
  let C₀ := (n : ℝ) / ((r : ℝ) * (n - r))
  have h_maxDeg : maxDeg n r ≤ n := Nat.min_le_left r (n - r) |>.trans (Nat.le_of_lt hrn)
  have c₀_pos : c₀ > 0 := by
    apply div_pos _ denom_pos
    have h1 : (maxDeg n r : ℝ) ≤ n := Nat.cast_le.mpr h_maxDeg
    linarith
  have C₀_pos : C₀ > 0 := by
    apply div_pos _ denom_pos
    exact Nat.cast_pos.mpr (Nat.lt_of_lt_of_le hr (Nat.le_of_lt hrn))
  use 1 / C₀, 1 / c₀
  refine ⟨by positivity, by positivity, ?_, ?_⟩
  · -- First bound: (1/C₀) * energy f ≤ degree_weighted f
    rw [energy_decomposition hr hrn f]
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ C₀_pos]
    unfold degree_weighted
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro s hs
    -- The `s = 0` term vanishes since `λ_0 = 1`; for `s ≥ 1` use `eigen_weight_bounds`
    by_cases hs0 : s = 0
    · simp only [hs0, Nat.cast_zero, zero_mul]
      rw [eigenval_zero_eq_one, sub_self, zero_mul]
    · have hs_pos : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr hs0
      have hs_deg : s ≤ maxDeg n r := by
        simp only [Finset.mem_range] at hs
        omega
      have ⟨_, hup⟩ := eigen_weight_bounds hr hrn hs_pos hs_deg
      -- l2NormSq is avg of squares, hence nonneg
      have h_nonneg : ‖degreeProj s f‖₂² ≥ 0 := by
        unfold l2NormSq l2Inner avg
        apply div_nonneg
        · apply Finset.sum_nonneg; intro x _; exact mul_self_nonneg (degreeProj s f x)
        · exact Nat.cast_nonneg' (Fintype.card (Slice n r))
      calc (1 - eigenval n r s) * ‖degreeProj s f‖₂²
          ≤ (C₀ * s) * ‖degreeProj s f‖₂² := by nlinarith
        _ = ↑s * ‖degreeProj s f‖₂² * C₀ := by ring
  · -- Second bound: degree_weighted f ≤ (1/c₀) * energy f
    rw [energy_decomposition hr hrn f]
    have hc₀ : 0 < c₀ := c₀_pos
    -- With `B` the energy sum, it suffices to show `degree_weighted f * c₀ ≤ B`
    set B :=
      ∑ s ∈ range (maxDeg n r + 1), (1 - eigenval n r s) * ‖f^{=s}‖₂² with hB
    have hmul : degree_weighted f * c₀ ≤ B := by
      subst B
      unfold degree_weighted
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro s hs
      by_cases hs0 : s = 0
      · simp only [hs0, Nat.cast_zero, zero_mul]
        rw [eigenval_zero_eq_one, sub_self, zero_mul]
      · have hs_pos : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr hs0
        have hs_deg : s ≤ maxDeg n r := by
          simp only [Finset.mem_range] at hs
          omega
        have ⟨hlo, _⟩ := eigen_weight_bounds hr hrn hs_pos hs_deg
        have h_nonneg : ‖degreeProj s f‖₂² ≥ 0 := by
          unfold l2NormSq l2Inner avg
          apply div_nonneg
          · apply Finset.sum_nonneg; intro x _; exact mul_self_nonneg (degreeProj s f x)
          · exact Nat.cast_nonneg' (Fintype.card (Slice n r))
        calc ↑s * ‖degreeProj s f‖₂² * c₀
            = (c₀ * s) * ‖degreeProj s f‖₂² := by ring
          _ ≤ (1 - eigenval n r s) * ‖degreeProj s f‖₂² := by nlinarith
    have : degree_weighted f ≤ B / c₀ :=
      (le_div_iff₀ hc₀).2 (by simpa [mul_comm, mul_left_comm, mul_assoc] using hmul)
    simpa [hB, div_eq_mul_inv, one_div, mul_assoc, mul_left_comm, mul_comm] using this

/-- Efron–Stein on the slice: for `0 < r < n` there are `c_θ, C_θ > 0` with
`c_θ · ∑_i I_i(f) ≤ ∑_s s · ‖f^{=s}‖₂² ≤ C_θ · ∑_i I_i(f)`, where `I_i` is
`normalizedInfluence`.

Since `∑_i I_i(f) = 2 · energy f` (`sum_normalizedInfluence_eq_two_energy`), this is
`degree_weighted_vs_energy` with `c_θ = c/2` and `C_θ = C/2`. -/
lemma efron_stein_slice
    (hr : 0 < r) (hrn : r < n)
    (f : Slice n r → ℝ) :
    ∃ (c_θ C_θ : ℝ), 0 < c_θ ∧ 0 < C_θ ∧
      let dw := degree_weighted f  -- ∑_{s≥0} s · ‖f^{=s}‖₂²
      let total_influence := ∑ i : Fin n, normalizedInfluence f i
      c_θ * total_influence ≤ dw ∧
      dw ≤ C_θ * total_influence := by
  obtain ⟨c, C, hc_pos, hC_pos, hc_bound, hC_bound⟩ := degree_weighted_vs_energy hr hrn f
  use c / 2, C / 2
  have h_infl : (∑ i : Fin n, normalizedInfluence f i) = 2 * energy f :=
    sum_normalizedInfluence_eq_two_energy f
  refine ⟨by positivity, by positivity, ?_, ?_⟩
  · -- Lower bound: (c/2) * total_influence ≤ degree_weighted
    calc c / 2 * (∑ i : Fin n, normalizedInfluence f i)
        = c / 2 * (2 * energy f) := by rw [h_infl]
      _ = c * energy f := by ring
      _ ≤ degree_weighted f := hc_bound
  · -- Upper bound: degree_weighted ≤ (C/2) * total_influence
    calc degree_weighted f
        ≤ C * energy f := hC_bound
      _ = C / 2 * (2 * energy f) := by ring
      _ = C / 2 * (∑ i : Fin n, normalizedInfluence f i) := by rw [h_infl]


end Slice.Fourier
