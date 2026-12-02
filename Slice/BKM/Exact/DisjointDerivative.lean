import Slice.BKM.Exact.CycleClassSums
import Mathlib.RepresentationTheory.Basic

/-!
# Exact energy of disjoint transposition derivatives

The sum of the signed disjoint second derivatives is the action of the
normalized class operator, multiplied by the number of ordered pairs.
The corresponding identity for the normalized Hermitian pairing also
uses that each disjoint derivative is self-adjoint and squares to four
times itself.
-/

namespace Slice.BKM.Exact

open scoped BigOperators Classical

noncomputable section

/-- The class operator `I - 2S + D`, where `S` and `D` average the
transpositions and double transpositions, respectively. -/
def disjointTranspositionClassOperator (N : ℕ) : MonoidAlgebra ℂ (Equiv.Perm (Fin N)) :=
  1 - (2 / ((appendixTranspositionPairs N).card : ℂ)) • transpositionClassSum N +
    (1 / ((appendixDoubleTranspositionClassSupport N).card : ℂ)) •
      appendixDoubleTranspositionClassSum N

/-- Each first transposition occurs with the same number of disjoint partners. -/
theorem appendixDisjointSource_sum_first {N : ℕ} {M : Type*} [AddCommMonoid M]
    (hN : 4 ≤ N) (g : (Fin N × Fin N) → M) :
    (∑ z ∈ appendixDisjointSource N, g z.1) =
      ((N - 2) * (N - 3) / 2 : ℕ) • ∑ p ∈ appendixTranspositionPairs N, g p := by
  unfold appendixDisjointSource
  rw [Finset.sum_sigma, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  change (∑ _q ∈ (appendixTranspositionPairs N).filter (appendixDisjointPair p), g p) = _
  rw [Finset.sum_const, appendixDisjointFilter_card hN hp]

theorem appendixDisjointSource_normalize_transpositions {N : ℕ} (hN : 4 ≤ N) :
    ((appendixDisjointSource N).card : ℂ) *
        (2 / ((appendixTranspositionPairs N).card : ℂ)) =
      2 * (((N - 2) * (N - 3) / 2 : ℕ) : ℂ) := by
  have hprod : 2 * 1 ≤ N * (N - 1) := Nat.mul_le_mul (by omega) (by omega)
  have hMnat : 0 < (appendixTranspositionPairs N).card := by
    rw [appendixTranspositionPairs_card]
    exact Nat.div_pos hprod (by norm_num)
  have hM : ((appendixTranspositionPairs N).card : ℂ) ≠ 0 := by exact_mod_cast hMnat.ne'
  rw [appendixDisjointSource_card_eq_pair_mul_filter hN, Nat.cast_mul]
  field_simp

theorem appendixDisjointSource_normalize_doubleTranspositions {N : ℕ} (hN : 4 ≤ N) :
    ((appendixDisjointSource N).card : ℂ) *
        (1 / ((appendixDoubleTranspositionClassSupport N).card : ℂ)) = 2 := by
  have hprod : 8 ≤ N * (N - 1) * (N - 2) * (N - 3) := by
    calc
      8 ≤ 4 * 3 * 2 * 1 := by norm_num
      _ ≤ N * (N - 1) * (N - 2) * (N - 3) :=
        Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul hN (by omega)) (by omega)) (by omega)
  have hCnat : 0 < (appendixDoubleTranspositionClassSupport N).card := by
    rw [appendixDoubleTranspositionClassSupport_card]
    exact Nat.div_pos hprod (by norm_num)
  have hC : ((appendixDoubleTranspositionClassSupport N).card : ℂ) ≠ 0 := by
    exact_mod_cast hCnat.ne'
  rw [appendixDisjointSource_card_eq_twice_class_card, Nat.cast_mul]
  field_simp
  norm_num

/-- Averaging the products of the two transposition differences gives the
normalized class operator. This identity holds in the group algebra. -/
theorem appendixDisjointSource_sum_products_eq_classOperator {N : ℕ} (hN : 4 ≤ N) :
    (∑ z ∈ appendixDisjointSource N,
        (1 - appendixPairTerm z.1) * (1 - appendixPairTerm z.2)) =
      (appendixDisjointSource N).card • disjointTranspositionClassOperator N := by
  have hfirst := appendixDisjointSource_sum_first hN (fun p => appendixPairTerm p)
  have hsecond := appendixDisjointSource_sum_swap (N := N) (fun p => appendixPairTerm p)
  have hprod :
      (∑ z ∈ appendixDisjointSource N, appendixPairTerm z.1 * appendixPairTerm z.2) =
        appendixDisjointFactorizationSum N := by
    unfold appendixDisjointSource appendixDisjointFactorizationSum
    rw [Finset.sum_sigma']
  have hterm (a b : MonoidAlgebra ℂ (Equiv.Perm (Fin N))) :
      (1 - a) * (1 - b) = 1 - a - b + a * b := by
    simp only [mul_sub, sub_mul, mul_one, one_mul]
    abel
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    ← hsecond, hfirst, hprod, appendixDisjointFactorizationSum_eq_doubleTranspositionClassSum]
  change _ - _ • transpositionClassSum N - _ • transpositionClassSum N + _ = _
  unfold disjointTranspositionClassOperator
  simp_rw [← Nat.cast_smul_eq_nsmul ℂ]
  simp only [smul_add, smul_sub, smul_smul]
  rw [appendixDisjointSource_normalize_transpositions hN,
    appendixDisjointSource_normalize_doubleTranspositions hN]
  module

/-- Permutations act linearly on complex-valued functions on the multislice. -/
def multisliceFunctionRepresentation {N c : ℕ} (κ : Fin c → ℕ) :
    Representation ℂ (Equiv.Perm (Fin N)) (Slice.FKN.Multislice N c κ → ℂ) where
  toFun := Slice.FKN.functionAction κ
  map_one' := LinearMap.ext appendixMultisliceFunctionAction_one
  map_mul' p q := LinearMap.ext fun f => (appendixMultisliceFunctionAction_mul p q f).symm

/-- The group-algebra action takes a product of two coordinate differences
to the signed four-term difference. -/
theorem multisliceFunctionRepresentation_disjointProduct {N c : ℕ} {κ : Fin c → ℕ}
    (p q : Fin N × Fin N) (f : Slice.FKN.Multislice N c κ → ℂ) :
    (multisliceFunctionRepresentation κ).asAlgebraHom
        ((1 - appendixPairTerm p) * (1 - appendixPairTerm q)) f =
      appendixDisjointSecondDerivComplex p q f := by
  simp only [map_mul, map_sub, map_one, appendixPairTerm, Representation.asAlgebraHom_of,
    mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self,
    multisliceFunctionRepresentation, MonoidHom.coe_mk, OneHom.coe_mk]
  unfold appendixDisjointSecondDerivComplex
  abel

/-- The sum of all ordered disjoint second derivatives is the action of the
class operator, scaled by the number of ordered disjoint pairs. -/
theorem appendixDisjointSource_sum_deriv_eq_operator {N c : ℕ} (hN : 4 ≤ N)
    {κ : Fin c → ℕ} (f : Slice.FKN.Multislice N c κ → ℂ) :
    (∑ z ∈ appendixDisjointSource N, appendixDisjointSecondDerivComplex z.1 z.2 f) =
      (appendixDisjointSource N).card •
        (multisliceFunctionRepresentation κ).asAlgebraHom (disjointTranspositionClassOperator N) f := by
  have h := congrArg (fun w => (multisliceFunctionRepresentation κ).asAlgebraHom w f)
    (appendixDisjointSource_sum_products_eq_classOperator hN)
  simp_rw [← Nat.cast_smul_eq_nsmul ℂ] at h ⊢
  simpa only [map_sum, LinearMap.sum_apply, multisliceFunctionRepresentation_disjointProduct,
    map_smul, LinearMap.smul_apply] using h

/-- The summed squared disjoint derivatives are four times the corresponding
quadratic form of the normalized class operator, with the same pair count. -/
theorem appendixComplexInner_disjointSource_sum_sq_eq_operator {N c : ℕ} (hN : 4 ≤ N)
    {κ : Fin c → ℕ} (f : Slice.FKN.Multislice N c κ → ℂ) :
    (∑ z ∈ appendixDisjointSource N,
      appendixComplexInner
        (appendixDisjointSecondDerivComplex z.1 z.2 f)
        (appendixDisjointSecondDerivComplex z.1 z.2 f)) =
      4 * (((appendixDisjointSource N).card : ℂ) *
        appendixComplexInner f
          ((multisliceFunctionRepresentation κ).asAlgebraHom (disjointTranspositionClassOperator N) f)) := by
  calc
    _ = ∑ z ∈ appendixDisjointSource N,
          4 * appendixComplexInner f (appendixDisjointSecondDerivComplex z.1 z.2 f) := by
      refine Finset.sum_congr rfl fun z hz => ?_
      obtain ⟨hp, hq⟩ := Finset.mem_sigma.mp hz
      obtain ⟨hq, hd⟩ := Finset.mem_filter.mp hq
      exact appendixComplexInner_disjointSecondDerivComplex_sq z.1 z.2 hp hq hd f
    _ = 4 * appendixComplexInner f
          (∑ z ∈ appendixDisjointSource N, appendixDisjointSecondDerivComplex z.1 z.2 f) := by
      rw [appendixComplexInner_sum_right, Finset.mul_sum]
    _ = _ := by
      rw [appendixDisjointSource_sum_deriv_eq_operator hN,
        ← Nat.cast_smul_eq_nsmul ℂ, appendixComplexInner_smul_right]

end

end Slice.BKM.Exact
