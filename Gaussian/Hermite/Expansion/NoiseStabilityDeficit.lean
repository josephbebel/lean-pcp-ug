import Gaussian.Hermite.Expansion.TruncationBounds
import Gaussian.Hermite.Expansion.Parseval
import Gaussian.Hermite.Expansion.CorrelatedParseval
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order
open Finset

/-!
# Noise-stability deficit and high-degree Hermite mass

For `0 < ρ < 1` and `f ∈ L²(γⁿ)`, with `Stab_ρ(f) = 𝔼_ρ[f(X) f(Y)]`:

* `Stab_ρ(f)` is nonnegative (`gaussianExpectation_nonneg`);
* it is bounded by `‖f‖₂² = ∫ f² dγⁿ` (`gaussianExpectation_le_integral_sq`);
* the deficit `‖f‖₂² - Stab_ρ(f)` controls the Hermite mass above degree `d`:
  `(1 - ρ^(d+1)) * highDegreeCoeffMass d f ≤ ‖f‖₂² - Stab_ρ(f)`
  (`highDegreeCoeffMass_mul_le_noiseStabilityDeficit`).

All three are proved by writing both quantities as series over Hermite coefficients,
`Stab_ρ(f) = ∑_α ρ^{|α|} f̂(α)²` (`correlatedParseval_coeff`) and `‖f‖₂² = ∑_α f̂(α)²`
(`hermiteCoeff_parseval`).
-/

namespace Gaussian
namespace Hermite

open scoped BigOperators InnerProductSpace
open BigOperators Real MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

local notation3 "μg" => (gaussianPi n)

private lemma summable_rho_mul_coeff_sq (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 μg) :
    Summable (fun α : Fin n → ℕ =>
      (ρ ^ (multiDegree (n := n) α)) * (hermiteCoeff (n := n) f α) ^ 2) := by
  simpa only using (summable_rho_mul_hermiteCoeff_sq (n := n) ρ hρ0 hρ1 f hf)

private lemma summable_one_sub_rho_mul_coeff_sq (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 μg) :
    Summable (fun α : Fin n → ℕ =>
      (1 - ρ ^ (multiDegree (n := n) α)) * (hermiteCoeff (n := n) f α) ^ 2) := by
  have hs := summable_hermiteCoeff_sq (n := n) f hf
  refine hs.of_norm_bounded (fun α => ?_)
  have hcoeff_nonneg : 0 ≤ (hermiteCoeff (n := n) f α) ^ 2 := sq_nonneg _
  have hfactor : ‖(1 - ρ ^ (multiDegree (n := n) α))‖ ≤ 1 := by
    have hle : ρ ^ (multiDegree (n := n) α) ≤ 1 := by
      simpa only using (pow_le_one₀ (n := multiDegree (n := n) α) hρ0 hρ1)
    have hge : 0 ≤ ρ ^ (multiDegree (n := n) α) := pow_nonneg hρ0 _
    -- So `0 ≤ 1 - ρ^k ≤ 1`, hence its norm is ≤ 1.
    have : |1 - ρ ^ (multiDegree (n := n) α)| ≤ 1 := by
      have : 0 ≤ 1 - ρ ^ (multiDegree (n := n) α) := sub_nonneg.mpr hle
      have : 1 - ρ ^ (multiDegree (n := n) α) ≤ 1 := by linarith [hge]
      simpa only [abs_of_nonneg (sub_nonneg.mpr hle), tsub_le_iff_right, le_add_iff_nonneg_right,
        ge_iff_le] using this
    simpa only [norm_eq_abs, ge_iff_le] using this
  calc
    ‖(1 - ρ ^ (multiDegree (n := n) α)) * (hermiteCoeff (n := n) f α) ^ 2‖
        = ‖(1 - ρ ^ (multiDegree (n := n) α))‖ * ‖(hermiteCoeff (n := n) f α) ^ 2‖ := by
            simp only [norm_mul, norm_eq_abs, norm_pow, sq_abs]
    _ ≤ 1 * ‖(hermiteCoeff (n := n) f α) ^ 2‖ := by
          exact mul_le_mul_of_nonneg_right hfactor (norm_nonneg _)
    _ = (hermiteCoeff (n := n) f α) ^ 2 := by
          simp only [norm_pow, norm_eq_abs, sq_abs, one_mul]

/-- Noise stability is nonnegative: `0 ≤ 𝔼_ρ[f(X) f(Y)]` for `0 < ρ < 1` and `f ∈ L²(γⁿ)`. -/
lemma gaussianExpectation_nonneg (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 μg) :
    0 ≤ gaussianExpectation (n := n) ρ (fun x y => f x * f y) := by
  have hparseval := correlatedParseval_coeff (n := n) ρ hρ f hf
  have hρ0 : 0 ≤ ρ := le_of_lt hρ.1
  have hterm : ∀ α : Fin n → ℕ,
      0 ≤ (ρ ^ (multiDegree (n := n) α)) * (hermiteCoeff (n := n) f α) ^ 2 := by
    intro α
    exact mul_nonneg (pow_nonneg hρ0 _) (sq_nonneg _)
  simpa only [hparseval, ge_iff_le] using (tsum_nonneg hterm)

/-- Noise stability is at most the squared norm: `𝔼_ρ[f(X) f(Y)] ≤ ∫ f² dγⁿ` for `0 < ρ < 1` and
`f ∈ L²(γⁿ)`. -/
lemma gaussianExpectation_le_integral_sq (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 μg) :
    gaussianExpectation (n := n) ρ (fun x y => f x * f y) ≤ ∫ x : Fin n → ℝ, (f x) ^ 2 ∂μg := by
  have hρ0 : 0 ≤ ρ := le_of_lt hρ.1
  have hρ1 : ρ ≤ 1 := le_of_lt hρ.2
  have hparseval_stab := correlatedParseval_coeff (n := n) ρ hρ f hf
  have hparseval_l2 := hermiteCoeff_parseval (n := n) f hf
  let B : (Fin n → ℕ) → ℝ :=
    fun α => (ρ ^ (multiDegree (n := n) α)) * (hermiteCoeff (n := n) f α) ^ 2
  let D : (Fin n → ℕ) → ℝ := fun α => (hermiteCoeff (n := n) f α) ^ 2
  have hB_summ : Summable B := summable_rho_mul_coeff_sq (n := n) ρ hρ0 hρ1 f hf
  have hD_summ : Summable D := summable_hermiteCoeff_sq (n := n) f hf
  have hD_nonneg : ∀ α, 0 ≤ D α := fun _ => sq_nonneg _
  have hB_nonneg : ∀ α, 0 ≤ B α := by
    intro α
    exact mul_nonneg (pow_nonneg hρ0 _) (sq_nonneg _)
  have hle_point : ∀ α, B α ≤ D α := by
    intro α
    have hpow : ρ ^ (multiDegree (n := n) α) ≤ 1 := by
      simpa only using (pow_le_one₀ (n := multiDegree (n := n) α) hρ0 hρ1)
    have hnonneg : 0 ≤ D α := hD_nonneg α
    -- `ρ^k * D ≤ 1 * D = D`.
    simpa only [ge_iff_le, one_mul] using (mul_le_mul_of_nonneg_right hpow hnonneg)
  -- Compare partial sums, then upgrade to `tsum`.
  have hfin : ∀ u : Finset (Fin n → ℕ), (∑ α ∈ u, B α) ≤ (∑' α, D α) := by
    intro u
    have hsum_le : (∑ α ∈ u, B α) ≤ ∑ α ∈ u, D α := by
      refine Finset.sum_le_sum ?_
      intro α hα
      exact hle_point α
    have hsum_tsum : (∑ α ∈ u, D α) ≤ ∑' α, D α :=
      hD_summ.sum_le_tsum u (fun α _ => hD_nonneg α)
    exact hsum_le.trans hsum_tsum
  have htsum : (∑' α, B α) ≤ ∑' α, D α :=
    Real.tsum_le_of_sum_le (ι := Fin n → ℕ) hB_nonneg (c := ∑' α, D α) (fun u => hfin u)
  simpa only [hparseval_stab, ge_iff_le, hparseval_l2, B, D] using htsum

/-- The noise-stability deficit controls the high-degree Hermite mass: for `0 < ρ < 1` and
`f ∈ L²(γⁿ)`, `(1 - ρ^(d+1)) · highDegreeCoeffMass d f ≤ ‖f‖₂² - 𝔼_ρ[f(X) f(Y)]`. -/
lemma highDegreeCoeffMass_mul_le_noiseStabilityDeficit (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (d : ℕ) (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 μg) :
    (1 - ρ ^ (d + 1)) * highDegreeCoeffMass (n := n) d f ≤
      (∫ x : Fin n → ℝ, (f x) ^ 2 ∂μg) - gaussianExpectation (n := n) ρ (fun x y => f x * f y) := by
  classical
  have hρ0 : 0 ≤ ρ := le_of_lt hρ.1
  have hρ1 : ρ ≤ 1 := le_of_lt hρ.2
  have hparseval_stab := correlatedParseval_coeff (n := n) ρ hρ f hf
  have hparseval_l2 := hermiteCoeff_parseval (n := n) f hf

  -- The deficit is the series `∑_α (1 - ρ^{|α|}) f̂(α)²` of nonnegative terms.
  let D : (Fin n → ℕ) → ℝ := fun α => (hermiteCoeff (n := n) f α) ^ 2
  let B : (Fin n → ℕ) → ℝ :=
    fun α => (ρ ^ (multiDegree (n := n) α)) * (hermiteCoeff (n := n) f α) ^ 2
  let E : (Fin n → ℕ) → ℝ :=
    fun α => (1 - ρ ^ (multiDegree (n := n) α)) * (hermiteCoeff (n := n) f α) ^ 2

  have hE_summ : Summable E :=
    summable_one_sub_rho_mul_coeff_sq (n := n) ρ hρ0 hρ1 f hf

  have hE_nonneg : ∀ α, 0 ≤ E α := by
    intro α
    have hpow : ρ ^ (multiDegree (n := n) α) ≤ 1 :=
      (pow_le_one₀ (n := multiDegree (n := n) α) hρ0 hρ1)
    have hfactor : 0 ≤ 1 - ρ ^ (multiDegree (n := n) α) := sub_nonneg.mpr hpow
    exact mul_nonneg hfactor (sq_nonneg (hermiteCoeff (n := n) f α))

  have hdef :
      (∫ x : Fin n → ℝ, (f x) ^ 2 ∂μg) - gaussianExpectation (n := n) ρ (fun x y => f x * f y) =
        ∑' α : Fin n → ℕ, E α := by
    -- `∫ f² = ∑ f̂(α)²` and `Stab_ρ(f) = ∑ ρ^{|α|} f̂(α)²`.
    have hD_summ : Summable D := summable_hermiteCoeff_sq (n := n) f hf
    have hB_summ : Summable B := summable_rho_mul_coeff_sq (n := n) ρ hρ0 hρ1 f hf
    have htsum_sub :
        (∑' α : Fin n → ℕ, D α) - (∑' α : Fin n → ℕ, B α) = ∑' α : Fin n → ℕ, (D α - B α) := by
      simpa only using (hD_summ.tsum_sub hB_summ).symm
    have hDB : ∀ α, D α - B α = E α := by
      intro α
      simp only [sub_eq_add_neg, right_distrib, one_mul, neg_mul, D, B, E]
    calc
      (∫ x : Fin n → ℝ, (f x) ^ 2 ∂μg) - gaussianExpectation (n := n) ρ (fun x y => f x * f y)
          = (∑' α : Fin n → ℕ, D α) - (∑' α : Fin n → ℕ, B α) := by
              simp only [hparseval_stab, hparseval_l2, D, B]
      _ = ∑' α : Fin n → ℕ, (D α - B α) := htsum_sub
      _ = ∑' α : Fin n → ℕ, E α := by
            refine tsum_congr ?_
            intro α
            simp only [hDB α]

  -- Compare `(1 - ρ^(d+1)) · highDegreeCoeffMass d f` with this series termwise.
  let C : (Fin n → ℕ) → ℝ := fun α => if d < multiDegree (n := n) α then D α else 0
  have hC_summ : Summable C := summable_highDegreeCoeffMass (n := n) (d := d) f hf
  have hC_nonneg : ∀ α, 0 ≤ C α := by
    intro α
    by_cases hdeg : d < multiDegree (n := n) α
    · -- Here `C α = D α = f̂(α)²`.
      have : 0 ≤ D α := by
        simpa only using (sq_nonneg (hermiteCoeff (n := n) f α))
      simpa only [C, hdeg, ↓reduceIte, ge_iff_le] using this
    · simp only [hdeg, ↓reduceIte, Std.le_refl, C]

  have hpoint : ∀ α, (1 - ρ ^ (d + 1)) * C α ≤ E α := by
    intro α
    by_cases hdeg : d < multiDegree (n := n) α
    · -- High-degree: `1 - ρ^(d+1) ≤ 1 - ρ^|α|`.
      have hpow : ρ ^ (multiDegree (n := n) α) ≤ ρ ^ (d + 1) := by
        apply pow_le_pow_of_le_one hρ0 hρ1
        exact Nat.succ_le_iff.2 hdeg
      have hsub : 1 - ρ ^ (d + 1) ≤ 1 - ρ ^ (multiDegree (n := n) α) := by
        linarith
      have hnonneg : 0 ≤ D α := by
        simpa only using (sq_nonneg (hermiteCoeff (n := n) f α))
      have := mul_le_mul_of_nonneg_right hsub hnonneg
      have hCα : C α = D α := by
        simp [C, hdeg]
      have hEα : E α = (1 - ρ ^ (multiDegree (n := n) α)) * D α := by
        rfl
      rw [hCα, hEα]
      exact this
    · -- Low-degree: `C α = 0`, so LHS = 0 ≤ E α.
      have : C α = 0 := by simp only [hdeg, ↓reduceIte, C]
      have hE : 0 ≤ E α := hE_nonneg α
      simpa only [this, mul_zero, ge_iff_le] using hE

  have hfin : ∀ u : Finset (Fin n → ℕ),
      (∑ α ∈ u, (1 - ρ ^ (d + 1)) * C α) ≤ (∑' α : Fin n → ℕ, E α) := by
    intro u
    have hsum_le : (∑ α ∈ u, (1 - ρ ^ (d + 1)) * C α) ≤ ∑ α ∈ u, E α := by
      refine Finset.sum_le_sum ?_
      intro α hα
      exact hpoint α
    have hsum_tsum : (∑ α ∈ u, E α) ≤ ∑' α : Fin n → ℕ, E α :=
      hE_summ.sum_le_tsum u (fun α _ => hE_nonneg α)
    exact hsum_le.trans hsum_tsum

  have htsum :
      (∑' α : Fin n → ℕ, (1 - ρ ^ (d + 1)) * C α) ≤ ∑' α : Fin n → ℕ, E α :=
    Real.tsum_le_of_sum_le (ι := Fin n → ℕ) (fun α => mul_nonneg (by
        have : ρ ^ (d + 1) ≤ 1 := by simpa only using (pow_le_one₀ (n := d + 1) hρ0 hρ1)
        exact sub_nonneg.mpr this) (hC_nonneg α))
      (c := ∑' α : Fin n → ℕ, E α) (fun u => hfin u)

  have hmul :
      (∑' α : Fin n → ℕ, (1 - ρ ^ (d + 1)) * C α) =
        (1 - ρ ^ (d + 1)) * (∑' α : Fin n → ℕ, C α) := by
    simpa only using (hC_summ.tsum_mul_left (1 - ρ ^ (d + 1)))

  have hC :
      (∑' α : Fin n → ℕ, C α) = highDegreeCoeffMass (n := n) d f := by
    simp only [highDegreeCoeffMass, C, D]

  simpa only [hdef, ge_iff_le, hmul, hC] using htsum

end
end Hermite
end Gaussian
