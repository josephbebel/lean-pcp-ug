import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

/-!
# The Cauchy–Schwarz bound for the cubic term

This file proves the real-arithmetic part of the bound on the cubic term `W` in the proof of
Proposition B.3 of Dinur's paper: two powerset identities and a Cauchy–Schwarz step.

* `sum_powerset_pow_eq`: `∑_{γ⊆α} x^{|γ|} y^{|α∖γ|} = (x+y)^{|α|}` (from `Finset.prod_add`);
* `coin_sq_sum_le`: for `0 ≤ τ ≤ 1/2`, `∑_{γ⊆α} ((1−τ)^{|γ|} τ^{|α∖γ|})² ≤ (1−τ)^{|α|}`,
  via `((1−τ)²+τ²)^{|α|} ≤ (1−τ)^{|α|}`, which holds since `τ ≤ 1−τ`;
* `inner_cs_sq_le`: the Cauchy–Schwarz step
  `(∑_{γ⊆α} |c_γ| (1−τ)^{|γ|} τ^{|α∖γ|})² ≤ M · (1−τ)^{|α|}` when `∑_{γ⊆α} c_γ² ≤ M`.
-/

namespace PCP.Dinur
section
namespace LongCode

open scoped BigOperators

/-- `∑_{γ⊆α} x^{|γ|} y^{|α∖γ|} = (x+y)^{|α|}` (the `Finset.prod_add` specialization to
constants). -/
theorem sum_powerset_pow_eq {ι : Type*} [DecidableEq ι] (α : Finset ι) (x y : ℝ) :
    (∑ γ ∈ α.powerset, x ^ γ.card * y ^ (α \ γ).card) = (x + y) ^ α.card := by
  have h := Finset.prod_add (fun _ : ι => x) (fun _ : ι => y) α
  simpa only [Finset.prod_const] using h.symm

/-- For `0 ≤ τ ≤ 1/2`, `∑_{γ⊆α} ((1−τ)^{|γ|} τ^{|α∖γ|})² ≤ (1−τ)^{|α|}`.  The left side
equals `((1−τ)² + τ²)^{|α|}`, and `(1−τ)² + τ² ≤ 1−τ` is equivalent to `τ ≤ 1−τ`. -/
theorem coin_sq_sum_le {ι : Type*} [DecidableEq ι] (α : Finset ι) (τ : ℝ)
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1 / 2) :
    (∑ γ ∈ α.powerset, ((1 - τ) ^ γ.card * τ ^ (α \ γ).card) ^ 2) ≤ (1 - τ) ^ α.card := by
  -- rewrite each summand as ((1−τ)²)^|γ| (τ²)^|α∖γ| and sum via the powerset identity
  have hrw : ∀ γ ∈ α.powerset,
      ((1 - τ) ^ γ.card * τ ^ (α \ γ).card) ^ 2
        = ((1 - τ) ^ 2) ^ γ.card * (τ ^ 2) ^ (α \ γ).card := by
    intro γ _
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
    ring_nf
  rw [Finset.sum_congr rfl hrw]
  rw [sum_powerset_pow_eq α ((1 - τ) ^ 2) (τ ^ 2)]
  -- ((1−τ)²+τ²)^|α| ≤ (1−τ)^|α|
  apply pow_le_pow_left₀ (by positivity)
  nlinarith [sq_nonneg τ, sq_nonneg (1 - τ)]

/-- **Cauchy–Schwarz, squared form.**  For `0 ≤ τ ≤ 1/2` and coefficients `c_γ` with
`∑_{γ⊆α} c_γ² ≤ M`, `(∑_{γ⊆α} |c_γ| (1−τ)^{|γ|} τ^{|α∖γ|})² ≤ M · (1−τ)^{|α|}`.  This is
Cauchy–Schwarz (`Finset.sum_mul_sq_le_sq_mul_sq`) combined with `coin_sq_sum_le`. -/
theorem inner_cs_sq_le {ι : Type*} [DecidableEq ι] (α : Finset ι) (τ : ℝ)
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1 / 2) (cγ : Finset ι → ℝ)
    (M : ℝ) (hM : (∑ γ ∈ α.powerset, (cγ γ) ^ 2) ≤ M) (hM0 : 0 ≤ M) :
    (∑ γ ∈ α.powerset, |cγ γ| * ((1 - τ) ^ γ.card * τ ^ (α \ γ).card)) ^ 2
      ≤ M * (1 - τ) ^ α.card := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq α.powerset
    (fun γ => |cγ γ|) (fun γ => (1 - τ) ^ γ.card * τ ^ (α \ γ).card)
  simp only [sq_abs] at hcs
  have hcoin := coin_sq_sum_le α τ hτ0 hτ
  have hsumc_nonneg : (0 : ℝ) ≤ ∑ γ ∈ α.powerset, (cγ γ) ^ 2 := by positivity
  -- (∑ |c| w)² ≤ (∑ c²)(∑ w²) ≤ M · (1−τ)^|α|
  calc (∑ γ ∈ α.powerset, |cγ γ| * ((1 - τ) ^ γ.card * τ ^ (α \ γ).card)) ^ 2
      ≤ (∑ γ ∈ α.powerset, (cγ γ) ^ 2)
          * (∑ γ ∈ α.powerset, ((1 - τ) ^ γ.card * τ ^ (α \ γ).card) ^ 2) := hcs
    _ ≤ M * (1 - τ) ^ α.card := by
        apply mul_le_mul hM hcoin (by positivity) hM0

end LongCode
end
end PCP.Dinur
