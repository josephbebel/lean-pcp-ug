import Slice.SymmetricGroup.Gram.Quintic.SixPrefix
import Slice.SymmetricGroup.FourthMomentTight
import Slice.SymmetricGroup.PermutationFiniteRange

/-!
# Symmetric-group hypercontractivity in degree six

The analytic influence estimate in large dimensions combines the prefix estimates at lengths
zero through six. The finite-dimensional bound covers the remaining dimensions.
-/

open Finset
open scoped BigOperators

noncomputable section

namespace Slice.SymmetricGroup

/-- Every normalized degree-six representation of an `ε`-pseudo-random function in the large
dimension range is analytically global with bound `2^144 ε`. -/
theorem isAnalyticallyGlobal_sextic_of_pseudoRandom {n : ℕ} (hn : 2^114 < n)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ j, CoefficientArray j n)
    (hrep : IsLayeredNormalizedRepresentation 6 F a)
    {ε : ℝ} (hpr : IsPseudoRandomPerm 6 ε F) :
    IsAnalyticallyGlobal 6 ((2 : ℝ)^144 * ε) a := by
  classical
  have hdn : 6 ≤ n := by norm_num at hn; omega
  let R0 : OrderedTuple 0 n := ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  have hmean : (∑ π : Equiv.Perm (Fin n), F π ^ 2) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤ ε := by
    have hh := permCondSq_le_of_pseudoRandomPerm (by decide : 0 ≤ 6) hdn hpr R0 R0
    simpa [permCondSq] using hh
  have hε : 0 ≤ ε := (show 0 ≤ (∑ π : Equiv.Perm (Fin n), F π ^ 2) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) by positivity).trans hmean
  intro s R V
  by_cases hs : s ≤ 6
  · interval_cases s
    · refine (permAnalyticInfluence_empty_le hdn F a hrep R V).trans ?_
      exact (mul_le_mul_of_nonneg_left hmean (by positivity)).trans
        (mul_le_mul_of_nonneg_right (by norm_num [Nat.factorial]) hε)
    · exact permAnalyticInfluence_singleton_le (by decide : 3 ≤ 6) hn F a hrep hpr R V
    · exact permAnalyticInfluence_sextic_two_prefix_le hn F a hrep hpr R V
    · exact permAnalyticInfluence_sextic_three_prefix_le hn F a hrep hpr R V
    · exact permAnalyticInfluence_sextic_four_prefix_le hn F a hrep hpr R V
    · exact (permAnalyticInfluence_sextic_five_prefix_le hn F a hrep hpr R V).trans
        (mul_le_mul_of_nonneg_right (by norm_num) hε)
    · exact permAnalyticInfluence_sextic_six_prefix_le hn F a hrep hpr R V
  · have hz : permAnalyticInfluence 6 a R V = 0 := by
      unfold permAnalyticInfluence
      apply sum_eq_zero
      intro k hk
      have hk' := mem_range.mp hk
      rw [dite_eq_right (by omega : ¬ s ≤ k)]
    rw [hz]
    positivity

/-- For `n ≥ 6`, the fourth moment of an `ε`-pseudo-random degree-at-most-six function
on `S_n` is at most `2^(40·6²) ε²`. -/
theorem hypercontractivity_symmetricGroup_degree_six {n : ℕ} (hdn : 6 ≤ n)
    (F : Equiv.Perm (Fin n) → ℝ) (hdeg : F ∈ permDegreeLE n 6)
    {ε : ℝ} (hpr : IsPseudoRandomPerm 6 ε F) :
    (∑ π : Equiv.Perm (Fin n), F π ^ 4) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
      ≤ 2 ^ (40 * (6 : ℕ)^2) * ε ^ 2 := by
  by_cases hsize : n ≤ 2^114
  · exact hypercontractivity_symmetricGroup_finite_dimensional hdn (by decide) (by omega)
      hsize F hdeg hpr
  · have hn : 2^114 < n := lt_of_not_ge hsize
    obtain ⟨a, hrep⟩ := exists_isLayeredNormalizedRepresentation 6 F hdeg
    have h32 : 32 * (6 : ℕ)^2 ≤ n := by norm_num at hn ⊢; omega
    have hglob := isAnalyticallyGlobal_sextic_of_pseudoRandom hn F a hrep hpr
    have h := AnalyticContraction.layered_permFourthMoment_le_large_tight
      (by decide) h32 F a hrep hglob
    refine h.trans ?_
    have hb : (2 : ℝ) ^ (24 * (6 : ℕ)^2 + 11 * 6 + 2) *
        (2 ^ (4 * (6 : ℕ)^2)) ^ 2 ≤ 2 ^ (40 * (6 : ℕ)^2) := by
      rw [← pow_mul, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by decide)
    have he : (2 : ℝ) ^ (24 * (6 : ℕ)^2 + 11 * 6 + 2) * (2 ^ (4 * (6 : ℕ)^2) * ε) ^ 2 =
        ((2 : ℝ) ^ (24 * (6 : ℕ)^2 + 11 * 6 + 2) * (2 ^ (4 * (6 : ℕ)^2)) ^ 2) * ε ^ 2 := by
      rw [mul_pow, mul_assoc]
    exact he.le.trans (mul_le_mul_of_nonneg_right hb (sq_nonneg ε))

end Slice.SymmetricGroup
