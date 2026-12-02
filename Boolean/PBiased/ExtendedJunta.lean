import Boolean.PBiased.RussoMargulis
import Mathlib.Tactic

/-!
# The size of an extended junta

In Khot–Minzer–Safra, *On Independent Sets, 2-to-2 Games and Grassmann Graphs* (KMS), a
Friedgut junta `J` of a family `F` is enlarged by every coordinate whose `q`-biased influence is
at least `2^(-10k)`. This file bounds the size of the enlarged set by `|J| + A/τ` using only that
the influences are nonnegative and sum to the average sensitivity `≤ A`, with no assumption on
how `J` was obtained.
-/

open scoped BigOperators
open BigOperators Finset

namespace Boolean
namespace RussoMargulis

noncomputable section

/-- The extended junta: `J` together with every coordinate whose `q`-biased influence on `F` is
at least `τ`. -/
def extendedJunta (n : ℕ) (q : ℝ) (F : Finset (Boolean.BooleanCube n))
    (J : Finset (Fin n)) (τ : ℝ) : Finset (Fin n) :=
  J ∪ (Finset.univ.filter
    (fun i => τ ≤ coordinateInfluence n q F i))

/-- If all influences are nonnegative and the average sensitivity of `F` is at most `A`, the
extended junta at threshold `τ > 0` has at most `|J| + A/τ` elements. -/
lemma extendedJunta_card_le
    (n : ℕ) (q : ℝ) (F : Finset (Boolean.BooleanCube n))
    (J : Finset (Fin n)) (τ A : ℝ)
    (hτ : 0 < τ)
    (hinfl : ∀ i, 0 ≤ coordinateInfluence n q F i)
    (hsens : averageSensitivity n q F ≤ A) :
    ((extendedJunta n q F J τ).card : ℝ) ≤
      (J.card : ℝ) + A / τ := by
  let high : Finset (Fin n) :=
    Finset.univ.filter (fun i => τ ≤ coordinateInfluence n q F i)
  have hhigh_lower :
      (high.card : ℝ) * τ ≤
        ∑ i ∈ high, coordinateInfluence n q F i := by
    calc
      (high.card : ℝ) * τ = ∑ i ∈ high, τ := by
        simp [nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ high, coordinateInfluence n q F i := by
        apply Finset.sum_le_sum
        intro i hi
        exact Finset.mem_filter.mp hi |>.2
  have hhigh_total :
      (∑ i ∈ high, coordinateInfluence n q F i) ≤
        averageSensitivity n q F := by
    simpa [averageSensitivity] using
      (Finset.sum_le_univ_sum_of_nonneg (s := high) hinfl)
  have hhigh_bound : (high.card : ℝ) ≤ A / τ := by
    apply (le_div_iff₀ hτ).2
    exact hhigh_lower.trans (hhigh_total.trans hsens)
  change ((J ∪ high).card : ℝ) ≤ (J.card : ℝ) + A / τ
  have hcardNat : (J ∪ high).card ≤ J.card + high.card :=
    Finset.card_union_le J high
  have hcardReal :
      ((J ∪ high).card : ℝ) ≤ (J.card : ℝ) + (high.card : ℝ) := by
    exact_mod_cast hcardNat
  calc
    ((J ∪ high).card : ℝ) ≤ (J.card : ℝ) + (high.card : ℝ) := hcardReal
    _ = (high.card : ℝ) + (J.card : ℝ) := by ring
    _ ≤ A / τ + (J.card : ℝ) := add_le_add_left hhigh_bound _
    _ = (J.card : ℝ) + A / τ := by ring

/-- The KMS cardinality estimate for the extended junta `EJ(x)` at threshold `2^(-10k)`: if the
average sensitivity of `F` is at most `2/δ`, then `|EJ| ≤ |J| + 2 · 2^(10k)/δ`. -/
theorem extendedJunta_card_le_paper
    (n : ℕ) (q : ℝ) (F : Finset (Boolean.BooleanCube n))
    (J : Finset (Fin n)) (k : ℕ) (δ : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (havg : averageSensitivity n q F ≤ 2 / δ) :
    ((extendedJunta n q F J ((2 : ℝ) ^ (10 * k))⁻¹).card : ℝ) ≤
      (J.card : ℝ) + 2 * (2 : ℝ) ^ (10 * k) / δ := by
  have hτ : 0 < ((2 : ℝ) ^ (10 * k))⁻¹ := by
    exact inv_pos.mpr (by positivity)
  have hinfl : ∀ i, 0 ≤ coordinateInfluence n q F i := by
    intro i
    exact coordinateInfluence_nonneg_of_mem_Icc n q F i hq0 hq1
  have hcard := extendedJunta_card_le n q F J
    ((2 : ℝ) ^ (10 * k))⁻¹ (2 / δ) hτ hinfl havg
  calc
    ((extendedJunta n q F J ((2 : ℝ) ^ (10 * k))⁻¹).card : ℝ) ≤
        (J.card : ℝ) + (2 / δ) / ((2 : ℝ) ^ (10 * k))⁻¹ := hcard
    _ = (J.card : ℝ) + 2 * (2 : ℝ) ^ (10 * k) / δ := by
      rw [div_inv_eq_mul]
      ring

end
end RussoMargulis
end Boolean
