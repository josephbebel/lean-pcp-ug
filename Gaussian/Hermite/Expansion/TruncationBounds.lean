import Gaussian.Hermite.LowDegree.Bounds
import Gaussian.Hermite.Expansion.Parseval
import Mathlib.Topology.Algebra.InfiniteSum.Real
open Finset

/-!
# Degree truncation bounds for Hermite noise stability

For `f ∈ L²(γⁿ)` and a degree `d`:

* `highDegreeCoeffMass d f`, the Hermite mass above degree `d`, and the low-degree mass
  `lowDegreeCoeffMass d f` add up to `∑_α f̂(α)² = ∫ f² dγⁿ`
  (`lowDegreeCoeffMass_add_highDegreeCoeffMass_eq_integral`);
* for `0 ≤ ρ ≤ 1`, the damped series `∑_α ρ^{|α|} f̂(α)²` is at most the low-degree mass plus
  `ρ^(d+1)` times the high-degree mass (`tsum_rho_pow_mul_coeff_sq_le_low_plus_tail`), and so is
  the noise stability `𝔼_ρ[f(X) f(Y)]` for `0 < ρ < 1` (`gaussianExpectation_le_low_plus_tail`).
-/

namespace Gaussian
namespace Hermite

open scoped BigOperators InnerProductSpace
open BigOperators Real MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

local notation3 "μg" => (gaussianPi n)

/-- The Hermite coefficient mass of `f` above degree `d`: `∑_{|α| > d} f̂(α)²`. -/
noncomputable def highDegreeCoeffMass (d : ℕ) (f : (Fin n → ℝ) → ℝ) : ℝ :=
  ∑' α : Fin n → ℕ, (if d < multiDegree (n := n) α then (hermiteCoeff (n := n) f α) ^ 2 else 0)

lemma summable_highDegreeCoeffMass (d : ℕ) (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 μg) :
    Summable (fun α : Fin n → ℕ =>
      (if d < multiDegree (n := n) α then (hermiteCoeff (n := n) f α) ^ 2 else 0)) := by
  have hs := summable_hermiteCoeff_sq (n := n) f hf
  refine hs.of_norm_bounded (fun α => ?_)
  by_cases hdeg : d < multiDegree (n := n) α
  · simp only [hdeg, ↓reduceIte, norm_pow, norm_eq_abs, sq_abs, Std.le_refl]
  · have hnonneg : 0 ≤ (hermiteCoeff (n := n) f α) ^ 2 :=
      sq_nonneg (hermiteCoeff (n := n) f α)
    simp only [hdeg, ↓reduceIte, norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ 0 from le_rfl), hnonneg]

/-- The low- and high-degree Hermite masses of `f ∈ L²(γⁿ)` add up to `∑_α f̂(α)²`. -/
lemma lowDegreeCoeffMass_add_highDegreeCoeffMass (d : ℕ) (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 μg) :
    lowDegreeCoeffMass (n := n) d f + highDegreeCoeffMass (n := n) d f =
      ∑' α : Fin n → ℕ, (hermiteCoeff (n := n) f α) ^ 2 := by
  classical
  let A : (Fin n → ℕ) → ℝ :=
    fun α => if multiDegree (n := n) α ≤ d then (hermiteCoeff (n := n) f α) ^ 2 else 0
  let C : (Fin n → ℕ) → ℝ :=
    fun α => if d < multiDegree (n := n) α then (hermiteCoeff (n := n) f α) ^ 2 else 0

  have hA_summ : Summable A := summable_lowDegreeCoeffMass (n := n) (d := d) f hf
  have hC_summ : Summable C := summable_highDegreeCoeffMass (n := n) (d := d) f hf

  -- `tsum (A + C) = tsum A + tsum C`.
  have hAC :
      (∑' α : Fin n → ℕ, (A α + C α)) = (∑' α : Fin n → ℕ, A α) + (∑' α : Fin n → ℕ, C α) := by
    simpa using (hA_summ.hasSum.add hC_summ.hasSum).tsum_eq

  -- Pointwise, the split recovers the full mass.
  have hsplit : ∀ α : Fin n → ℕ, A α + C α = (hermiteCoeff (n := n) f α) ^ 2 := by
    intro α
    by_cases hdeg : multiDegree (n := n) α ≤ d
    · have : ¬ d < multiDegree (n := n) α := Nat.not_lt_of_ge hdeg
      simp [A, C, hdeg, this]
    · have : d < multiDegree (n := n) α := Nat.lt_of_not_ge hdeg
      simp [A, C, hdeg, this]

  unfold lowDegreeCoeffMass highDegreeCoeffMass
  change (∑' α : Fin n → ℕ, A α) + (∑' α : Fin n → ℕ, C α) =
    ∑' α : Fin n → ℕ, (hermiteCoeff (n := n) f α) ^ 2
  calc
    (∑' α : Fin n → ℕ, A α) + (∑' α : Fin n → ℕ, C α) =
        ∑' α : Fin n → ℕ, (A α + C α) := by
          simpa only using hAC.symm
    _ = ∑' α : Fin n → ℕ, (hermiteCoeff (n := n) f α) ^ 2 := by
          refine tsum_congr ?_
          intro α
          simpa only using hsplit α

/-- The low- and high-degree Hermite masses of `f ∈ L²(γⁿ)` add up to `∫ f² dγⁿ` (Parseval). -/
lemma lowDegreeCoeffMass_add_highDegreeCoeffMass_eq_integral (d : ℕ) (f : (Fin n → ℝ) → ℝ)
    (hf : MemLp f 2 μg) :
    lowDegreeCoeffMass (n := n) d f + highDegreeCoeffMass (n := n) d f =
      ∫ x : Fin n → ℝ, (f x) ^ 2 ∂μg := by
  -- Combine the splitting with Parseval.
  have hsplit := lowDegreeCoeffMass_add_highDegreeCoeffMass (n := n) (d := d) f hf
  have hparseval := hermiteCoeff_parseval (n := n) f hf
  simpa only [hsplit] using hparseval

/-- For `0 ≤ ρ ≤ 1` and `f ∈ L²(γⁿ)`, `∑_α ρ^{|α|} f̂(α)² ≤ L + ρ^(d+1) H`, where `L` and `H` are
the Hermite mass of `f` up to degree `d` and above degree `d`. -/
lemma tsum_rho_pow_mul_coeff_sq_le_low_plus_tail (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (d : ℕ) (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 μg) :
    (∑' α : Fin n → ℕ, (ρ ^ (multiDegree (n := n) α)) * (hermiteCoeff (n := n) f α) ^ 2) ≤
      lowDegreeCoeffMass (n := n) d f + ρ ^ (d + 1) * highDegreeCoeffMass (n := n) d f := by
  classical
  let B : (Fin n → ℕ) → ℝ :=
    fun α => (ρ ^ (multiDegree (n := n) α)) * (hermiteCoeff (n := n) f α) ^ 2
  let A : (Fin n → ℕ) → ℝ :=
    fun α => if multiDegree (n := n) α ≤ d then (hermiteCoeff (n := n) f α) ^ 2 else 0
  let C : (Fin n → ℕ) → ℝ :=
    fun α => if d < multiDegree (n := n) α then (hermiteCoeff (n := n) f α) ^ 2 else 0
  let R : (Fin n → ℕ) → ℝ := fun α => A α + ρ ^ (d + 1) * C α

  have hB_summ : Summable B := summable_rho_mul_hermiteCoeff_sq (n := n) ρ hρ0 hρ1 f hf
  have hB_nonneg : ∀ α, 0 ≤ B α := by
    intro α
    exact mul_nonneg (pow_nonneg hρ0 _) (sq_nonneg (hermiteCoeff (n := n) f α))

  have hA_summ : Summable A := summable_lowDegreeCoeffMass (n := n) (d := d) f hf
  have hC_summ : Summable C := summable_highDegreeCoeffMass (n := n) (d := d) f hf
  have hR_summ : Summable R := by
    have htail : Summable (fun α => ρ ^ (d + 1) * C α) := hC_summ.mul_left (ρ ^ (d + 1))
    exact hA_summ.add htail

  have hR_nonneg : ∀ α, 0 ≤ R α := by
    intro α
    have hA_nonneg : 0 ≤ A α := by
      by_cases hdeg : multiDegree (n := n) α ≤ d
      · simpa [A, hdeg] using (sq_nonneg (hermiteCoeff (n := n) f α))
      · simp only [hdeg, ↓reduceIte, Std.le_refl, A]
    have hC_nonneg : 0 ≤ C α := by
      by_cases hdeg : d < multiDegree (n := n) α
      · simpa [C, hdeg] using (sq_nonneg (hermiteCoeff (n := n) f α))
      · simp only [hdeg, ↓reduceIte, Std.le_refl, C]
    exact add_nonneg hA_nonneg (mul_nonneg (pow_nonneg hρ0 _) hC_nonneg)

  -- Termwise bound: `B α ≤ R α`.
  have hpoint : ∀ α, B α ≤ R α := by
    intro α
    by_cases hdeg : multiDegree (n := n) α ≤ d
    · -- low degree: `ρ^{|α|} ≤ 1`, so damped mass ≤ mass.
      have hρpow : ρ ^ (multiDegree (n := n) α) ≤ 1 := by
        simpa using (pow_le_one₀ (n := multiDegree (n := n) α) hρ0 hρ1)
      have hnonneg : 0 ≤ (hermiteCoeff (n := n) f α) ^ 2 :=
        sq_nonneg (hermiteCoeff (n := n) f α)
      have : B α ≤ (hermiteCoeff (n := n) f α) ^ 2 := by
        simpa [B, mul_one] using (mul_le_mul_of_nonneg_right hρpow hnonneg)
      -- Here `A α = f̂(α)²` and `C α = 0`, so `R α = f̂(α)²`.
      have hA : A α = (hermiteCoeff (n := n) f α) ^ 2 := by simp [A, hdeg]
      have hC : C α = 0 := by
        have hnot : ¬ d < multiDegree (n := n) α := Nat.not_lt_of_ge hdeg
        simp [C, hnot]
      simpa only [R, hA, hC, mul_zero, add_zero, ge_iff_le] using this
    · -- high degree: `d < |α|`, so `ρ^{|α|} ≤ ρ^{d+1}`.
      have hlt : d < multiDegree (n := n) α := Nat.lt_of_not_ge hdeg
      have hpow : ρ ^ (multiDegree (n := n) α) ≤ ρ ^ (d + 1) := by
        apply pow_le_pow_of_le_one hρ0 hρ1
        exact Nat.succ_le_iff.2 hlt
      have hnonneg : 0 ≤ (hermiteCoeff (n := n) f α) ^ 2 :=
        sq_nonneg (hermiteCoeff (n := n) f α)
      have : B α ≤ ρ ^ (d + 1) * (hermiteCoeff (n := n) f α) ^ 2 := by
        simpa [B, mul_assoc] using (mul_le_mul_of_nonneg_right hpow hnonneg)
      -- Here `R α = ρ^(d+1) C α` with `C α = f̂(α)²`.
      have hAzero : A α = 0 := by simp [A, hdeg]
      have hCval : C α = (hermiteCoeff (n := n) f α) ^ 2 := by simp [C, hlt]
      simpa only [R, hAzero, hCval, zero_add, ge_iff_le] using this

  -- Finite partial sums are bounded by the `tsum` of `R`.
  have hfin : ∀ u : Finset (Fin n → ℕ), (∑ α ∈ u, B α) ≤ ∑' α, R α := by
    intro u
    have hsum_le : (∑ α ∈ u, B α) ≤ ∑ α ∈ u, R α := by
      refine Finset.sum_le_sum ?_
      intro α hα
      exact hpoint α
    have hsum_tsum : (∑ α ∈ u, R α) ≤ ∑' α, R α :=
      hR_summ.sum_le_tsum u (fun α _ => hR_nonneg α)
    exact hsum_le.trans hsum_tsum

  -- Take `tsum` bounds from partial sums.
  have htsum : (∑' α : Fin n → ℕ, B α) ≤ ∑' α, R α :=
    Real.tsum_le_of_sum_le (ι := Fin n → ℕ) hB_nonneg (c := ∑' α, R α) (fun u => hfin u)

  -- Rewrite the RHS `tsum R` as `lowDegreeCoeffMass + ρ^(d+1) * highDegreeCoeffMass`.
  have hR_tsum :
      (∑' α : Fin n → ℕ, R α) =
        (∑' α : Fin n → ℕ, A α) + (ρ ^ (d + 1)) * (∑' α : Fin n → ℕ, C α) := by
    have htail : (∑' α : Fin n → ℕ, ρ ^ (d + 1) * C α) = ρ ^ (d + 1) * (∑' α : Fin n → ℕ, C α) :=
      (hC_summ.tsum_mul_left (ρ ^ (d + 1)))
    have hadd :
        (∑' α : Fin n → ℕ, (A α + ρ ^ (d + 1) * C α)) =
          (∑' α : Fin n → ℕ, A α) + (∑' α : Fin n → ℕ, ρ ^ (d + 1) * C α) := by
      simpa using (hA_summ.hasSum.add (hC_summ.mul_left (ρ ^ (d + 1))).hasSum).tsum_eq
    simp only [hadd, htail, R]

  simpa only [lowDegreeCoeffMass, highDegreeCoeffMass, ge_iff_le, hR_tsum] using htsum

/-- For `0 < ρ < 1` and `f ∈ L²(γⁿ)`, `𝔼_ρ[f(X) f(Y)] ≤ L + ρ^(d+1) H`, where `L` and `H` are the
Hermite mass of `f` up to degree `d` and above degree `d`. -/
lemma gaussianExpectation_le_low_plus_tail (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (d : ℕ) (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 μg) :
    gaussianExpectation (n := n) ρ (fun x y => f x * f y) ≤
      lowDegreeCoeffMass (n := n) d f + ρ ^ (d + 1) * highDegreeCoeffMass (n := n) d f := by
  have hρ0 : 0 ≤ ρ := le_of_lt hρ.1
  have hρ1 : ρ ≤ 1 := le_of_lt hρ.2
  -- Use correlated Parseval to rewrite the expectation as the Hermite series.
  have hparseval := correlatedParseval_coeff (n := n) ρ hρ f hf
  have hbound := tsum_rho_pow_mul_coeff_sq_le_low_plus_tail (n := n) (ρ := ρ) hρ0 hρ1 (d := d) f hf
  simpa only [hparseval, ge_iff_le] using hbound

end
end Hermite
end Gaussian
