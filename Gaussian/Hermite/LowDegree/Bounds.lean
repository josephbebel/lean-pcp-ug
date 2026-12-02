import Gaussian.Hermite.Expansion.CorrelatedParseval
import Mathlib.Topology.Algebra.InfiniteSum.Real
open Finset

/-!
# Low-degree Hermite mass bounded by Gaussian noise stability

This file relates the low-degree Hermite coefficient mass `∑_{|α| ≤ d} ĉ_α²`
(`lowDegreeCoeffMass`) to the noise stability `𝔼[f(X) f(Y)]` of `ρ`-correlated Gaussians:

`ρ^d · (low-degree mass) ≤ ∑_α ρ^{|α|} ĉ_α²` for `0 ≤ ρ ≤ 1`, and the right side equals
`𝔼[f(X) f(Y)]` for `0 < ρ < 1` by correlated Parseval.
-/

namespace Gaussian
namespace Hermite

open scoped BigOperators InnerProductSpace
open BigOperators Real MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

local notation3 "μg" => (gaussianPi n)

/-- The Hermite coefficient mass of `f` up to degree `d`: `∑_{|α| ≤ d} f̂(α)²`. -/
noncomputable def lowDegreeCoeffMass (d : ℕ) (f : (Fin n → ℝ) → ℝ) : ℝ :=
  ∑' α : Fin n → ℕ, (if multiDegree (n := n) α ≤ d then (hermiteCoeff (n := n) f α) ^ 2 else 0)

lemma summable_hermiteCoeff_sq (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 μg) :
    Summable (fun α : Fin n → ℕ => (hermiteCoeff (n := n) f α) ^ 2) := by
  -- Bessel on the orthonormal Hermite basis.
  have hv : Orthonormal ℝ (hermiteL2 (n := n)) := hermiteL2_orthonormal (n := n)
  have hs :
      Summable (fun α : Fin n → ℕ => (⟪hermiteL2 (n := n) α, hf.toLp f⟫_ℝ) ^ 2) := by
    simpa only [norm_eq_abs, sq_abs] using
      (Orthonormal.inner_products_summable (𝕜 := ℝ) (v := hermiteL2 (n := n)) (x := hf.toLp f) hv)
  -- Rewrite the inner products as `hermiteCoeff`.
  have hfun :
      (fun α : Fin n → ℕ => (⟪hermiteL2 (n := n) α, hf.toLp f⟫_ℝ) ^ 2) =
        fun α : Fin n → ℕ => (hermiteCoeff (n := n) f α) ^ 2 := by
    funext α
    simp only [hermiteCoeff_eq_inner_hermiteL2_toLp (n := n) f hf α]
  simpa only [hfun] using hs

lemma summable_lowDegreeCoeffMass (d : ℕ) (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 μg) :
    Summable (fun α : Fin n → ℕ =>
      (if multiDegree (n := n) α ≤ d then (hermiteCoeff (n := n) f α) ^ 2 else 0)) := by
  have hs := summable_hermiteCoeff_sq (n := n) f hf
  -- Bounded by the square-summable coefficients.
  refine hs.of_norm_bounded (fun α => ?_)
  by_cases hdeg : multiDegree (n := n) α ≤ d
  · simp only [hdeg, ↓reduceIte, norm_pow, norm_eq_abs, sq_abs, Std.le_refl]
  · have hnonneg : 0 ≤ (hermiteCoeff (n := n) f α) ^ 2 :=
      sq_nonneg (hermiteCoeff (n := n) f α)
    simp only [hdeg, ↓reduceIte, norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ 0 from le_rfl), hnonneg]

lemma summable_rho_mul_hermiteCoeff_sq (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 μg) :
    Summable (fun α : Fin n → ℕ => (ρ ^ (multiDegree (n := n) α)) * (hermiteCoeff (n := n) f α) ^ 2) := by
  have hs := summable_hermiteCoeff_sq (n := n) f hf
  refine hs.of_norm_bounded (fun α => ?_)
  have hρpow : ‖ρ ^ (multiDegree (n := n) α)‖ ≤ 1 := by
    have : |ρ ^ (multiDegree (n := n) α)| ≤ 1 := by
      simpa only [abs_of_nonneg (pow_nonneg hρ0 _)] using
        (pow_le_one₀ (n := multiDegree (n := n) α) hρ0 hρ1)
    simpa only [norm_pow, norm_eq_abs, ge_iff_le, abs_pow] using this
  have hnonneg : 0 ≤ (hermiteCoeff (n := n) f α) ^ 2 := sq_nonneg _
  calc
    ‖(ρ ^ (multiDegree (n := n) α)) * (hermiteCoeff (n := n) f α) ^ 2‖
        = ‖ρ ^ (multiDegree (n := n) α)‖ * ‖(hermiteCoeff (n := n) f α) ^ 2‖ := by
            simp only [norm_mul, norm_pow, norm_eq_abs, sq_abs]
    _ ≤ 1 * ‖(hermiteCoeff (n := n) f α) ^ 2‖ := by
          exact mul_le_mul_of_nonneg_right hρpow (norm_nonneg _)
    _ = (hermiteCoeff (n := n) f α) ^ 2 := by
          simp only [norm_pow, norm_eq_abs, sq_abs, one_mul]

/-- For `0 ≤ ρ ≤ 1` and `f ∈ L²(γⁿ)`, `ρ^d · ∑_{|α| ≤ d} f̂(α)² ≤ ∑_α ρ^{|α|} f̂(α)²`. -/
lemma rho_pow_mul_lowDegreeCoeffMass_le_tsum (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (d : ℕ) (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 μg) :
    ρ ^ d * lowDegreeCoeffMass (n := n) d f ≤
      ∑' α : Fin n → ℕ, (ρ ^ (multiDegree (n := n) α)) * (hermiteCoeff (n := n) f α) ^ 2 := by
  classical
  let A : (Fin n → ℕ) → ℝ :=
    fun α => if multiDegree (n := n) α ≤ d then (hermiteCoeff (n := n) f α) ^ 2 else 0
  let B : (Fin n → ℕ) → ℝ :=
    fun α => (ρ ^ (multiDegree (n := n) α)) * (hermiteCoeff (n := n) f α) ^ 2

  have hB_summ : Summable B := summable_rho_mul_hermiteCoeff_sq (n := n) ρ hρ0 hρ1 f hf
  have hB_nonneg : ∀ α, 0 ≤ B α := by
    intro α
    have : 0 ≤ ρ ^ (multiDegree (n := n) α) := pow_nonneg hρ0 _
    exact mul_nonneg this (sq_nonneg _)

  have hA_summ : Summable A := summable_lowDegreeCoeffMass (n := n) (d := d) f hf

  have hfin : ∀ u : Finset (Fin n → ℕ), (∑ α ∈ u, (ρ ^ d) * A α) ≤ (∑' α, B α) := by
    intro u
    have hpoint : ∀ α, (ρ ^ d) * A α ≤ B α := by
      intro α
      by_cases hdeg : multiDegree (n := n) α ≤ d
      · have hpow : ρ ^ d ≤ ρ ^ (multiDegree (n := n) α) :=
          pow_le_pow_of_le_one hρ0 hρ1 hdeg
        have hnonneg : 0 ≤ (hermiteCoeff (n := n) f α) ^ 2 := sq_nonneg _
        simpa only [A, B, hdeg, ↓reduceIte, ge_iff_le,  mul_assoc, mul_left_comm, mul_comm] using
          (mul_le_mul_of_nonneg_right hpow hnonneg)
      · have hnonneg : 0 ≤ B α := hB_nonneg α
        simpa only [A, hdeg, ↓reduceIte, mul_zero, ge_iff_le] using hnonneg
    have hsum_le : (∑ α ∈ u, (ρ ^ d) * A α) ≤ ∑ α ∈ u, B α := by
      refine Finset.sum_le_sum ?_
      intro α hα
      have := hpoint α
      simpa only [ge_iff_le] using this
    have hsum_tsum : (∑ α ∈ u, B α) ≤ ∑' α, B α :=
      hB_summ.sum_le_tsum u (fun α _ => hB_nonneg α)
    exact hsum_le.trans hsum_tsum

  -- Turn the finite-sum bound into a `tsum` bound.
  have hnonneg : ∀ α, 0 ≤ (ρ ^ d) * A α := by
    intro α
    exact mul_nonneg (pow_nonneg hρ0 _) (by
      by_cases hdeg : multiDegree (n := n) α ≤ d <;> simp only [hdeg, ↓reduceIte, sq_nonneg, Std.le_refl, A])
  have htsum : (∑' α : Fin n → ℕ, (ρ ^ d) * A α) ≤ ∑' α, B α :=
    Real.tsum_le_of_sum_le (ι := Fin n → ℕ) hnonneg (c := ∑' α, B α) (fun u => hfin u)

  -- Rewrite the left-hand side as `ρ^d * lowDegreeCoeffMass d f`.
  have hmul :
      (∑' α : Fin n → ℕ, (ρ ^ d) * A α) = (ρ ^ d) * (∑' α : Fin n → ℕ, A α) := by
    simpa only using (hA_summ.tsum_mul_left (ρ ^ d))

  -- And `∑' A = lowDegreeCoeffMass`.
  have hA : (∑' α : Fin n → ℕ, A α) = lowDegreeCoeffMass (n := n) d f := by
    simp only [lowDegreeCoeffMass, A]

  simpa only [ge_iff_le, hmul, hA] using htsum

/-- For `0 < ρ < 1` and `f ∈ L²(γⁿ)`, `ρ^d · ∑_{|α| ≤ d} f̂(α)² ≤ 𝔼_ρ[f(X) f(Y)]`. -/
lemma rho_pow_mul_lowDegreeCoeffMass_le_gaussianExpectation (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (d : ℕ) (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 μg) :
    ρ ^ d * lowDegreeCoeffMass (n := n) d f ≤
      gaussianExpectation (n := n) ρ (fun x y => f x * f y) := by
  have hρ0 : 0 ≤ ρ := le_of_lt hρ.1
  have hρ1 : ρ ≤ 1 := le_of_lt hρ.2
  -- Use correlated Parseval to rewrite the expectation as the Hermite series.
  have hseries :=
    rho_pow_mul_lowDegreeCoeffMass_le_tsum (n := n) (ρ := ρ) hρ0 hρ1 (d := d) f hf
  have hparseval :=
    correlatedParseval_coeff (n := n) ρ hρ f hf
  simpa only [hparseval, ge_iff_le] using hseries

end
end Hermite
end Gaussian
