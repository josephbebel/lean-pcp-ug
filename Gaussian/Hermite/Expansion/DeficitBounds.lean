import Gaussian.Hermite.Expansion.NoiseStabilityDeficit
import Gaussian.Hermite.Expansion.CoeffMassBounds
open Finset

/-!
# Consequences of the noise-stability deficit

With the deficit `δ = ‖f‖₂² - 𝔼_ρ[f(X) f(Y)]` (`noiseStabilityDeficit`) and `0 < ρ < 1`:

* the Hermite mass above degree `d` is at most `δ / (1 - ρ^(d+1))`
  (`highDegreeCoeffMass_le_deficit_div`);
* hence `𝔼_ρ[f(X) f(Y)]` is at most the mass up to degree `d` plus `ρ^(d+1) δ / (1 - ρ^(d+1))`
  (`gaussianExpectation_le_low_plus_deficit_term`).
-/

namespace Gaussian
namespace Hermite

open scoped BigOperators InnerProductSpace
open BigOperators Real MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

local notation3 "μg" => (gaussianPi n)

/-- The noise-stability deficit `‖f‖₂² - 𝔼_ρ[f(X) f(Y)]`, where `(X, Y)` is a `ρ`-correlated
Gaussian pair. -/
noncomputable def noiseStabilityDeficit (ρ : ℝ) (f : (Fin n → ℝ) → ℝ) : ℝ :=
  (∫ x : Fin n → ℝ, (f x) ^ 2 ∂μg) - gaussianExpectation (n := n) ρ (fun x y => f x * f y)

lemma one_sub_rho_pow_pos (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) (d : ℕ) : 0 < 1 - ρ ^ (d + 1) := by
  have hρ0 : 0 ≤ ρ := le_of_lt hρ.1
  have hρ1 : ρ ^ (d + 1) < 1 := by
    refine pow_lt_one₀ hρ0 hρ.2 ?_
    exact Nat.succ_ne_zero d
  exact (sub_pos.2 hρ1)

/-- For `0 < ρ < 1` and `f ∈ L²(γⁿ)`, the Hermite mass of `f` above degree `d` is at most
`noiseStabilityDeficit ρ f / (1 - ρ^(d+1))`. -/
lemma highDegreeCoeffMass_le_deficit_div (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (d : ℕ) (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 μg) :
    highDegreeCoeffMass (n := n) d f ≤
      noiseStabilityDeficit (n := n) ρ f / (1 - ρ ^ (d + 1)) := by
  have hpos : 0 < 1 - ρ ^ (d + 1) := one_sub_rho_pow_pos ρ hρ d
  -- Start from `(1 - ρ^(d+1)) * highDegreeCoeffMass ≤ deficit`.
  have hkey :
      (1 - ρ ^ (d + 1)) * highDegreeCoeffMass (n := n) d f ≤ noiseStabilityDeficit (n := n) ρ f := by
    simpa [noiseStabilityDeficit] using
      (highDegreeCoeffMass_mul_le_noiseStabilityDeficit (n := n) (ρ := ρ) hρ (d := d) f hf)
  -- Divide by the positive factor `1 - ρ^(d+1)`.
  have hkey' :
      highDegreeCoeffMass (n := n) d f * (1 - ρ ^ (d + 1)) ≤ noiseStabilityDeficit (n := n) ρ f := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using hkey
  exact (le_div_iff₀ hpos).2 hkey'

/-- For `0 < ρ < 1` and `f ∈ L²(γⁿ)`, `𝔼_ρ[f(X) f(Y)] ≤ L + ρ^(d+1) δ / (1 - ρ^(d+1))`, where `L`
is the Hermite mass of `f` up to degree `d` and `δ` is the noise-stability deficit. -/
lemma gaussianExpectation_le_low_plus_deficit_term (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (d : ℕ) (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 μg) :
    gaussianExpectation (n := n) ρ (fun x y => f x * f y) ≤
      lowDegreeCoeffMass (n := n) d f +
        (ρ ^ (d + 1)) * (noiseStabilityDeficit (n := n) ρ f / (1 - ρ ^ (d + 1))) := by
  have htail :=
    gaussianExpectation_le_low_plus_tail (n := n) (ρ := ρ) hρ (d := d) f hf
  have hhigh :=
    highDegreeCoeffMass_le_deficit_div (n := n) (ρ := ρ) hρ (d := d) f hf
  have hρ0 : 0 ≤ ρ := le_of_lt hρ.1
  have hmul :
      ρ ^ (d + 1) * highDegreeCoeffMass (n := n) d f ≤
        ρ ^ (d + 1) * (noiseStabilityDeficit (n := n) ρ f / (1 - ρ ^ (d + 1))) := by
    exact mul_le_mul_of_nonneg_left hhigh (pow_nonneg hρ0 _)
  linarith

end
end Hermite
end Gaussian
