import Slice.SymmetricGroup.Gram.Restriction

/-!
# Conditional means of a permutation function and their energy

For `F : S_n → ℝ` and ordered `d`-tuples `S`, `T`, the fiber `{π : π(S) = T}` has `(n-d)!`
elements. This file collects the conditional means `E[F | π(S) = T]` into the coefficient array
`permConditionalMeanArray d n F` (§6, the direct approach, of Filmus–Kindler–Lifshitz–Minzer,
*Hypercontractivity on the symmetric group*) and proves:

* `permConditionalMeanArray_pairing`: the array is adjoint to `coefficientRepresentation`, up
  to the factor `(n-d)!`;
* `isNormalizedArray_permConditionalMeanArray`: if `F` is orthogonal to every function of degree
  `< d`, the array satisfies the normalizing relations of Definition 6.1;
* `permConditionalMeanArray_mass_le`: for such `F` and `4d ≤ n`, the Gram upper bound
  `coefficient_gram_upper_bound` and Cauchy–Schwarz give
  `(n-d)! · ∑_{S,T} E[F | π(S) = T]² ≤ 2 · d! · ∑_π F(π)²`;
* `normalized_restriction_conditional_mean_mass_le`: for a normalized degree-`(s+t)` array
  restricted to a prefix matching `R ↦ V`, the squared conditional means over all completions of
  `R` and `V` are bounded by `2 · t! · (n-s)_t · E[f² | π(R) = V]`.
-/

namespace Slice.SymmetricGroup

open Finset
open scoped BigOperators
noncomputable section

/-- The array of conditional means `E[F | π(S) = T]`: the sum of `F` over the fiber
`{π : π(S) = T}`, divided by its cardinality `(n-d)!`. -/
def permConditionalMeanArray (d n : ℕ) (F : Equiv.Perm (Fin n) → ℝ) :
    CoefficientArray d n := fun S T =>
  (∑ π : Equiv.Perm (Fin n), permMonomial S T π * F π) /
    (Nat.factorial (n - d) : ℝ)

/-- The conditional-mean array is invariant under reindexing `S` and `T` by the same permutation of
the tuple positions. -/
theorem isCoordinateSymmetric_permConditionalMeanArray {d n : ℕ}
    (F : Equiv.Perm (Fin n) → ℝ) :
    IsCoordinateSymmetric (permConditionalMeanArray d n F) := by
  intro σ S T
  dsimp only [permConditionalMeanArray]
  rw [permMonomial_reindex σ S T]

/-- Adjointness: `∑_π (coefficientRepresentation a)(π) F(π)` equals `(n-d)!` times the coefficient
pairing of `a` with the conditional-mean array of `F`. -/
theorem permConditionalMeanArray_pairing {d n : ℕ}
    (F : Equiv.Perm (Fin n) → ℝ) (a : CoefficientArray d n) :
    (∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π * F π) =
      (Nat.factorial (n - d) : ℝ) *
        coefficientPairing d n a (permConditionalMeanArray d n F) := by
  classical
  let C : ℝ := Nat.factorial (n - d)
  have hC : 0 < C := by dsimp [C]; positivity
  have hmean (S T : OrderedTuple d n) :
      (∑ π : Equiv.Perm (Fin n), permMonomial S T π * F π) =
        C * permConditionalMeanArray d n F S T := by
    dsimp only [permConditionalMeanArray, C]
    field_simp
  have hexpand :
      (∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π * F π) =
        ∑ S : OrderedTuple d n, ∑ T : OrderedTuple d n,
          a S T * ∑ π : Equiv.Perm (Fin n), permMonomial S T π * F π := by
    simp only [coefficientRepresentation, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro S hS
    rw [sum_comm]
    apply sum_congr rfl
    intro T hT
    simp only [mul_assoc, mul_sum]
  rw [hexpand]
  simp_rw [hmean]
  simp only [C, coefficientPairing_apply, mul_sum, mul_left_comm]

/-- If `F` is orthogonal to every function of degree `< d`, its conditional-mean array satisfies
the normalizing relations of Definition 6.1. -/
theorem isNormalizedArray_permConditionalMeanArray {d n : ℕ}
    (F : Equiv.Perm (Fin n) → ℝ)
    (horth : ∀ k : ℕ, k < d → ∀ G : Equiv.Perm (Fin n) → ℝ,
      G ∈ permDegreeLE n k → (∑ π : Equiv.Perm (Fin n), G π * F π) = 0) :
    IsNormalizedArray d (permConditionalMeanArray d n F) := by
  classical
  cases d with
  | zero => trivial
  | succ k =>
    have hmem : permConditionalMeanArray (k + 1) n F ∈ normalizedArrays k n := by
      apply (mem_normalizedArrays_iff _).mpr
      intro a ha
      have hzero := horth k (Nat.lt_succ_self k) (coefficientRepresentation a)
        (coefficientRepresentation_mem_permDegreeLE_of_mem_lowerCorrectionArrays ha)
      have hpair := permConditionalMeanArray_pairing F a
      rw [hzero] at hpair
      exact (mul_eq_zero.mp hpair.symm).resolve_left (by positivity)
    exact ⟨isSourceNormalized_of_mem_normalizedArrays hmem,
      isTargetNormalized_of_mem_normalizedArrays hmem,
      isCoordinateSymmetric_permConditionalMeanArray F⟩

/-- For `4d ≤ n` and `F` orthogonal to every function of degree `< d`,
`(n-d)! · ∑_{S,T} E[F | π(S) = T]² ≤ 2 · d! · ∑_π F(π)²`.
The orthogonality hypothesis is needed: a nonzero constant function violates the bound at positive
degree. -/
theorem permConditionalMeanArray_mass_le {d n : ℕ}
    (hn : 4 * d ≤ n) (F : Equiv.Perm (Fin n) → ℝ)
    (horth : ∀ k : ℕ, k < d → ∀ G : Equiv.Perm (Fin n) → ℝ,
      G ∈ permDegreeLE n k → (∑ π : Equiv.Perm (Fin n), G π * F π) = 0) :
    (Nat.factorial (n - d) : ℝ) *
      (∑ S : OrderedTuple d n, ∑ T : OrderedTuple d n,
        permConditionalMeanArray d n F S T ^ 2) ≤
      2 * (Nat.factorial d : ℝ)*∑ π : Equiv.Perm (Fin n), F π ^ 2 := by
  classical
  let A := permConditionalMeanArray d n F
  let C : ℝ := Nat.factorial (n - d)
  let M : ℝ := ∑ S : OrderedTuple d n, ∑ T : OrderedTuple d n, A S T ^ 2
  let E : ℝ := ∑ π : Equiv.Perm (Fin n), F π ^ 2
  have hC : 0 < C := by dsimp [C]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hbudget := coefficient_gram_upper_bound hn A
    (isNormalizedArray_permConditionalMeanArray F horth)
  have hcs := sum_mul_sq_le_sq_mul_sq (s := (univ : Finset (Equiv.Perm (Fin n))))
    (coefficientRepresentation A) F
  have hdual : (∑ π : Equiv.Perm (Fin n), coefficientRepresentation A π * F π) = C * M := by
    simpa only [A, C, M, coefficientPairing_apply, pow_two] using permConditionalMeanArray_pairing F A
  rw [hdual] at hcs
  have hmain : (C * M) ^ 2 ≤ (2 * (Nat.factorial d : ℝ) * C * M) * E :=
    hcs.trans (mul_le_mul_of_nonneg_right hbudget hE)
  change C * M ≤ 2 * (Nat.factorial d : ℝ) * E
  by_cases hz : M = 0
  · rw [hz, mul_zero]
    positivity
  · have hpos : 0 < C * M := mul_pos hC (lt_of_le_of_ne hM (Ne.symm hz))
    apply (mul_le_mul_iff_left₀ hpos).mp
    convert hmain using 1 <;> ring

/-- The conditional-mean entry at `(S, T)` is the average of `F` over the extensions
`prefixExtendPermutation S T ρ`, `ρ ∈ S_{n-d}`. -/
theorem permConditionalMeanArray_eq_prefix_mean {d n : ℕ}
    (F : Equiv.Perm (Fin n) → ℝ) (S T : OrderedTuple d n) :
    permConditionalMeanArray d n F S T =
      (∑ ρ : Equiv.Perm (Fin (n - d)), F (prefixExtendPermutation S T ρ)) /
        (Fintype.card (Equiv.Perm (Fin (n - d))) : ℝ) := by
  classical
  have hsub :
      (∑ π ∈ univ.filter (fun π : Equiv.Perm (Fin n) => ∀ i, π (S.val i) = T.val i), F π) =
        ∑ π : permConstraintFiber S T, F π.val :=
    sum_subtype
      (p := fun π : Equiv.Perm (Fin n) => ∀ i, π (S.val i) = T.val i)
      (univ.filter (fun π : Equiv.Perm (Fin n) => ∀ i, π (S.val i) = T.val i))
      (by intro π; simp) F
  simp only [permConditionalMeanArray, permMonomial, ite_mul, one_mul, zero_mul, ← sum_filter]
  rw [hsub, sum_prefixPermutationEquiv S T F, Fintype.card_perm, Fintype.card_fin]

/-- For a normalized degree-`(s+t)` array `a`, prefix tuples `R`, `V` and `4t ≤ n - s`, the squared
conditional means of `coefficientRepresentation a` over all completions `(R, I)`, `(V, J)` sum to at
most `2 · t! · (n-s)_t · E[f² | π(R) = V]`. The proof applies `permConditionalMeanArray_mass_le` on
`S_{n-s}`, where the needed lower-degree orthogonality is `normalized_restriction_pairing_eq_zero`.
-/
theorem normalized_restriction_conditional_mean_mass_le {s t n : ℕ}
    (hn : 4 * t ≤ n - s) (a : CoefficientArray (s + t) n)
    (ha : IsNormalizedArray (s + t) a) (R V : OrderedTuple s n) :
    (∑ I : OrderedTuple t (n - s), ∑ J : OrderedTuple t (n - s),
      permConditionalMeanArray (s + t) n (coefficientRepresentation a)
        (coefficientRestrictionTuple R I) (coefficientRestrictionTuple V J) ^ 2) ≤
      2 * (Nat.factorial t : ℝ) * ((n - s).descFactorial t : ℝ) *
        permCondSq (coefficientRepresentation a) R V := by
  classical
  let F : Equiv.Perm (Fin (n - s)) → ℝ :=
    fun ρ => coefficientRepresentation a (prefixExtendPermutation R V ρ)
  let C : ℝ := Nat.factorial ((n - s) - t)
  let D : ℝ := (n - s).descFactorial t
  have hC : 0 < C := by dsimp [C]; positivity
  have horth (k : ℕ) (hk : k < t) (G : Equiv.Perm (Fin (n - s)) → ℝ)
      (hG : G ∈ permDegreeLE (n - s) k) :
      (∑ ρ : Equiv.Perm (Fin (n - s)), G ρ * F ρ) = 0 :=
    normalized_restriction_pairing_eq_zero (by omega : s + k < s + t) a ha R V G hG
  have h := permConditionalMeanArray_mass_le hn F horth
  have hentry (I J : OrderedTuple t (n - s)) :
      permConditionalMeanArray t (n - s) F I J =
        permConditionalMeanArray (s + t) n (coefficientRepresentation a)
          (coefficientRestrictionTuple R I) (coefficientRestrictionTuple V J) := by
    dsimp only [permConditionalMeanArray, F]
    rw [sum_prefix_extension_monomial_mul R V I J]
    simp only [Nat.sub_sub]
  simp_rw [hentry] at h
  have hcard : (Fintype.card (Equiv.Perm (Fin (n - s))) : ℝ) = C * D := by
    simp only [Fintype.card_perm, Fintype.card_fin]
    dsimp only [C, D]
    exact_mod_cast (Nat.factorial_mul_descFactorial (by omega : t ≤ n - s)).symm
  rw [permCondSq_eq_prefix_complement_mean, hcard]
  apply (mul_le_mul_iff_left₀ hC).mp
  change _ ≤ 2 * (Nat.factorial t : ℝ) * D *
    ((∑ ρ : Equiv.Perm (Fin (n - s)), F ρ ^ 2)/(C * D)) * C
  convert h using 1
  · ring
  · have hD : 0 < D := by
      dsimp [D]
      exact_mod_cast Nat.descFactorial_pos.mpr (by omega : t ≤ n - s)
    field_simp

end

end Slice.SymmetricGroup
