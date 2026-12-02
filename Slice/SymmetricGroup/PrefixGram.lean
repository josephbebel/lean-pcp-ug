import Slice.SymmetricGroup.CoefficientGram
import Slice.SymmetricGroup.PrefixPermutation

/-!
# Nonnegativity of the Gram components with a fixed shared matching

For a normalized array `a` of degree `s + t` and a prefix pair `(R, V)` of length `s`, consider
the part of the expanded second moment `∑_π (coefficientRepresentation a π)²` coming from index
pairs whose two matching supports intersect in exactly the support of `(R, V)`. Writing both
index pairs as extensions of `(R, V)` by tails on the remaining `n - s` coordinates, and using that
on permutations compatible with both monomials the intersection is exactly the prefix if and only
if the tail sources are disjoint (`pairSupport_inter_eq_prefix_iff`), this component equals
`((s+t).descFactorial s)² · ((n-s) - 2t)!` times a sum of squares of support-fibre sums of the
restricted array `coefficientRestriction a R V` (`gram_intersection_prefix_eq`). In particular it
is nonnegative (`gram_intersection_prefix_nonneg`), which is the input to the Gram lower bound of
`Slice.SymmetricGroup.GramLowerBound`.
-/

namespace Slice.SymmetricGroup

open Finset
open scoped BigOperators

noncomputable section

/-- The full Gram sum of the restricted array `coefficientRestriction a R V`, with the monomials
extended by `(R, V)` and summed over `S_n`, equals the second moment over `S_{n-s}` of the
restricted representation. -/
theorem prefix_coefficient_gram_eq_secondMoment {s t n : ℕ}
    (a : CoefficientArray (s+t) n) (R V : OrderedTuple s n) :
    (∑ I : OrderedTuple t (n-s), ∑ J : OrderedTuple t (n-s),
      coefficientRestriction a R V I J *
        ∑ U : OrderedTuple t (n-s), ∑ W : OrderedTuple t (n-s),
          coefficientRestriction a R V U W *
            ∑ π : Equiv.Perm (Fin n),
              permMonomial (coefficientRestrictionTuple R I) (coefficientRestrictionTuple V J) π *
              permMonomial (coefficientRestrictionTuple R U) (coefficientRestrictionTuple V W) π) =
    ∑ ρ : Equiv.Perm (Fin (n-s)), coefficientRepresentation (coefficientRestriction a R V) ρ^2 := by
  simp_rw [sum_permMonomial_common_prefix_mul]
  exact (coefficient_secondMoment_expansion (coefficientRestriction a R V)).symm

/-- For a normalized array, the part of the restricted Gram sum with disjoint tail sources equals
`((n-s) - 2t)!` times the sum over pairs of supports `(A, B)` of the squared sum of the restricted
coefficients with source support `A` and target support `B`. -/
theorem prefix_disjoint_gram_eq_support_sq {s t n : ℕ}
    (a : CoefficientArray (s+t) n) (ha : IsNormalizedArray (s+t) a)
    (R V : OrderedTuple s n) :
    (∑ I : OrderedTuple t (n-s), ∑ J : OrderedTuple t (n-s),
      coefficientRestriction a R V I J *
        ∑ U : {U : OrderedTuple t (n-s) // ∀ i, U.val i ∉ univ.image I.val},
          ∑ W : OrderedTuple t (n-s), coefficientRestriction a R V U.val W *
            ∑ π : Equiv.Perm (Fin n),
              permMonomial (coefficientRestrictionTuple R I) (coefficientRestrictionTuple V J) π *
              permMonomial (coefficientRestrictionTuple R U.val) (coefficientRestrictionTuple V W) π) =
    (Nat.factorial ((n-s)-(t+t)) : ℝ) *
      ∑ A : Finset (Fin (n-s)), ∑ B : Finset (Fin (n-s)),
        (∑ I : OrderedTuple t (n-s), ∑ J : OrderedTuple t (n-s),
          if univ.image I.val=A ∧ univ.image J.val=B then coefficientRestriction a R V I J else 0)^2 := by
  classical
  simp_rw [sum_permMonomial_common_prefix_mul]
  exact disjoint_permutation_gram_eq_support_sq (coefficientRestriction a R V)
    (isNormalizedArray_coefficientRestriction a ha R V)

/-- The disjoint-tail part of the restricted Gram sum of a normalized array is nonnegative. -/
theorem prefix_disjoint_gram_nonneg {s t n : ℕ}
    (a : CoefficientArray (s+t) n) (ha : IsNormalizedArray (s+t) a)
    (R V : OrderedTuple s n) :
    0 ≤ ∑ I : OrderedTuple t (n-s), ∑ J : OrderedTuple t (n-s),
      coefficientRestriction a R V I J *
        ∑ U : {U : OrderedTuple t (n-s) // ∀ i, U.val i ∉ univ.image I.val},
          ∑ W : OrderedTuple t (n-s), coefficientRestriction a R V U.val W *
            ∑ π : Equiv.Perm (Fin n),
              permMonomial (coefficientRestrictionTuple R I) (coefficientRestrictionTuple V J) π *
              permMonomial (coefficientRestrictionTuple R U.val) (coefficientRestrictionTuple V W) π := by
  rw [prefix_disjoint_gram_eq_support_sq a ha R V]
  positivity

/-- The matching support of an extended pair `(R ∘ I, V ∘ J)` consists of the pairs of `(R, V)`
and the pairs of the tail `(I, J)` placed on the complement coordinates. -/
theorem mem_pairSupport_coefficientRestrictionTuple {s t n : ℕ}
    (R V : OrderedTuple s n) (I J : OrderedTuple t (n-s)) (q : Fin (n*n)) :
    q∈orderedTuplePairSupport (coefficientRestrictionTuple R I) (coefficientRestrictionTuple V J) ↔
      q∈orderedTuplePairSupport R V ∨ ∃ i : Fin t,
        pairCoordinate (orderedTupleEmbeddingComplement ⟨R.val,R.property⟩ (I.val i))
          (orderedTupleEmbeddingComplement ⟨V.val,V.property⟩ (J.val i)) = q := by
  classical
  simp only [orderedTuplePairSupport,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨r,hr⟩
    revert hr
    refine Fin.addCases ?_ ?_ r
    · intro i hi
      left
      exact ⟨i,by simpa only [coefficientRestrictionTuple,orderedTupleAppend,Fin.append_left] using hi⟩
    · intro i hi
      right
      exact ⟨i,by simpa only [coefficientRestrictionTuple,orderedTupleAppend,Fin.append_right] using hi⟩
  · rintro (⟨i,hi⟩ | ⟨i,hi⟩)
    · exact ⟨Fin.castAdd t i,by simpa only [coefficientRestrictionTuple,orderedTupleAppend,Fin.append_left] using hi⟩
    · exact ⟨Fin.natAdd s i,by simpa only [coefficientRestrictionTuple,orderedTupleAppend,Fin.append_right] using hi⟩

/-- A tail pair placed on the complement coordinates is not in the matching support of
`(R, V)`. -/
theorem pairSupport_complement_not_mem_prefix {s t n : ℕ}
    (R V : OrderedTuple s n) (I J : OrderedTuple t (n-s)) (i : Fin t) :
    pairCoordinate (orderedTupleEmbeddingComplement ⟨R.val,R.property⟩ (I.val i))
      (orderedTupleEmbeddingComplement ⟨V.val,V.property⟩ (J.val i)) ∉ orderedTuplePairSupport R V := by
  classical
  intro h
  obtain ⟨j,hj,hji⟩ := mem_image.mp h
  have hs := congrArg Prod.fst ((finProdFinEquiv (m := n) (n := n)).injective hji)
  exact orderedTupleEmbeddingComplement_mem ⟨R.val,R.property⟩ (I.val i)
    (mem_image.mpr ⟨j,mem_univ j,hs⟩)

/-- For a permutation `ρ` of the complement compatible with both tails, the matching supports of
`(R ∘ I, V ∘ J)` and `(R ∘ U, V ∘ W)` intersect in exactly the support of `(R, V)` if and only if
the tail sources `I` and `U` are disjoint. -/
theorem pairSupport_inter_eq_prefix_iff {s t u n : ℕ}
    (R V : OrderedTuple s n) (I J : OrderedTuple t (n-s)) (U W : OrderedTuple u (n-s))
    (ρ : Equiv.Perm (Fin (n-s))) (hI : ∀ i, ρ (I.val i)=J.val i)
    (hU : ∀ i, ρ (U.val i)=W.val i) :
    orderedTuplePairSupport (coefficientRestrictionTuple R I) (coefficientRestrictionTuple V J) ∩
      orderedTuplePairSupport (coefficientRestrictionTuple R U) (coefficientRestrictionTuple V W) =
        orderedTuplePairSupport R V ↔ (∀ i, U.val i ∉ univ.image I.val) := by
  classical
  constructor
  · intro hinter j hj
    obtain ⟨i,hi,hij⟩ := mem_image.mp hj
    have htarget : J.val i=W.val j := (hI i).symm.trans ((congrArg ρ hij).trans (hU j))
    let q := pairCoordinate (orderedTupleEmbeddingComplement ⟨R.val,R.property⟩ (I.val i))
      (orderedTupleEmbeddingComplement ⟨V.val,V.property⟩ (J.val i))
    have hq : q ∈ orderedTuplePairSupport R V := by
      rw [← hinter]
      apply mem_inter.mpr
      constructor
      · exact (mem_pairSupport_coefficientRestrictionTuple R V I J q).mpr (Or.inr ⟨i,rfl⟩)
      · apply (mem_pairSupport_coefficientRestrictionTuple R V U W q).mpr
        right
        refine ⟨j,?_⟩
        dsimp only [q]
        rw [hij,htarget]
    exact pairSupport_complement_not_mem_prefix R V I J i hq
  · intro hdisjoint
    apply subset_antisymm
    · intro q hq
      have hfirst := (mem_pairSupport_coefficientRestrictionTuple R V I J q).mp (mem_inter.mp hq).1
      rcases hfirst with hpre | ⟨i,hi⟩
      · exact hpre
      · have hsecond := (mem_pairSupport_coefficientRestrictionTuple R V U W q).mp (mem_inter.mp hq).2
        rcases hsecond with hpre | ⟨j,hj⟩
        · rw [← hi] at hpre
          exact False.elim (pairSupport_complement_not_mem_prefix R V I J i hpre)
        · have hpair := (finProdFinEquiv (m := n) (n := n)).injective (hi.trans hj.symm)
          have hs := (orderedTupleEmbeddingComplement ⟨R.val,R.property⟩).injective
            (congrArg Prod.fst hpair)
          exact False.elim (hdisjoint j (mem_image.mpr ⟨i,mem_univ i,hs⟩))
    · intro q hq
      exact mem_inter.mpr
        ⟨(mem_pairSupport_coefficientRestrictionTuple R V I J q).mpr (Or.inl hq),
          (mem_pairSupport_coefficientRestrictionTuple R V U W q).mpr (Or.inl hq)⟩

/-- The pairing of two extended monomials, restricted to the case that their supports intersect in
exactly the support of `(R, V)`, equals the same pairing restricted to disjoint tail sources. -/
theorem sum_permMonomial_inter_prefix {s t u n : ℕ}
    (R V : OrderedTuple s n) (I J : OrderedTuple t (n-s)) (U W : OrderedTuple u (n-s)) :
    (if orderedTuplePairSupport (coefficientRestrictionTuple R I) (coefficientRestrictionTuple V J) ∩
        orderedTuplePairSupport (coefficientRestrictionTuple R U) (coefficientRestrictionTuple V W) =
          orderedTuplePairSupport R V then
      ∑ π : Equiv.Perm (Fin n),
        permMonomial (coefficientRestrictionTuple R I) (coefficientRestrictionTuple V J) π *
        permMonomial (coefficientRestrictionTuple R U) (coefficientRestrictionTuple V W) π else 0) =
    (if (∀ i, U.val i ∉ univ.image I.val) then
      ∑ ρ : Equiv.Perm (Fin (n-s)), permMonomial I J ρ * permMonomial U W ρ else 0) := by
  classical
  rw [sum_permMonomial_common_prefix_mul]
  have hite (p : Prop) [Decidable p] :
      (if p then ∑ ρ : Equiv.Perm (Fin (n-s)), permMonomial I J ρ * permMonomial U W ρ else 0) =
      ∑ ρ : Equiv.Perm (Fin (n-s)), if p then permMonomial I J ρ * permMonomial U W ρ else 0 := by
    by_cases h : p <;> simp only [h,ite_true,ite_false,sum_const_zero]
  rw [hite,hite]
  apply sum_congr rfl
  intro ρ hρ
  by_cases hI : ∀ i, ρ (I.val i)=J.val i
  · by_cases hU : ∀ i, ρ (U.val i)=W.val i
    · simp only [pairSupport_inter_eq_prefix_iff R V I J U W ρ hI hU]
    · simp [permMonomial,hU]
  · simp [permMonomial,hI]

/-- A normalized array is coordinate-symmetric; at degree `0` this holds trivially. -/
theorem isCoordinateSymmetric_of_isNormalizedArray {d n : ℕ}
    (a : CoefficientArray d n) (ha : IsNormalizedArray d a) : IsCoordinateSymmetric a := by
  cases d with
  | zero =>
    intro σ S T
    have hs : orderedTupleReindex σ S=S := by
      apply Subtype.ext
      funext i
      exact Fin.elim0 i
    have ht : orderedTupleReindex σ T=T := by
      apply Subtype.ext
      funext i
      exact Fin.elim0 i
    rw [hs,ht]
  | succ d => exact ha.coordinateSymmetric

/-- For a normalized array `a` of degree `s + t`, the component of the expanded second moment whose
matching supports intersect in exactly the support of `(R, V)` equals
`((s+t).descFactorial s)² · ((n-s) - 2t)!` times the sum over pairs of supports `(A, B)` of the
squared support-fibre sums of `coefficientRestriction a R V`. -/
theorem gram_intersection_prefix_eq {s t n : ℕ}
    (a : CoefficientArray (s+t) n) (ha : IsNormalizedArray (s+t) a)
    (R V : OrderedTuple s n) :
    (∑ S : OrderedTuple (s+t) n, ∑ T : OrderedTuple (s+t) n,
      ∑ U : OrderedTuple (s+t) n, ∑ W : OrderedTuple (s+t) n,
        a S T * a U W *
          (if orderedTuplePairSupport S T ∩ orderedTuplePairSupport U W=orderedTuplePairSupport R V then
            ∑ π : Equiv.Perm (Fin n), permMonomial S T π * permMonomial U W π else 0)) =
    (((s+t).descFactorial s : ℝ)^2) * (Nat.factorial ((n-s)-(t+t)) : ℝ) *
      ∑ A : Finset (Fin (n-s)), ∑ B : Finset (Fin (n-s)),
        (∑ I : OrderedTuple t (n-s), ∑ J : OrderedTuple t (n-s),
          if univ.image I.val=A ∧ univ.image J.val=B then coefficientRestriction a R V I J else 0)^2 := by
  classical
  let G : OrderedTuple (s+t) n → OrderedTuple (s+t) n →
      OrderedTuple (s+t) n → OrderedTuple (s+t) n → ℝ := fun S T U W =>
    a S T * a U W *
      (if orderedTuplePairSupport S T ∩ orderedTuplePairSupport U W=orderedTuplePairSupport R V then
        ∑ π : Equiv.Perm (Fin n), permMonomial S T π * permMonomial U W π else 0)
  have hsym := isCoordinateSymmetric_of_isNormalizedArray a ha
  have hleft : ∀ σ S T U W, G (orderedTupleReindex σ S) (orderedTupleReindex σ T) U W = G S T U W := by
    intro σ S T U W
    dsimp only [G]
    rw [hsym σ S T,orderedTuplePairSupport_reindex]
    have hk : (∑ π : Equiv.Perm (Fin n),
        permMonomial (orderedTupleReindex σ S) (orderedTupleReindex σ T) π * permMonomial U W π) =
        ∑ π : Equiv.Perm (Fin n), permMonomial S T π * permMonomial U W π := by
      apply sum_congr rfl
      intro π hπ
      rw [congrFun (permMonomial_reindex σ S T) π]
    rw [hk]
  have hright : ∀ σ S T U W, G S T (orderedTupleReindex σ U) (orderedTupleReindex σ W) = G S T U W := by
    intro σ S T U W
    dsimp only [G]
    rw [hsym σ U W,orderedTuplePairSupport_reindex]
    have hk : (∑ π : Equiv.Perm (Fin n),
        permMonomial S T π * permMonomial (orderedTupleReindex σ U) (orderedTupleReindex σ W) π) =
        ∑ π : Equiv.Perm (Fin n), permMonomial S T π * permMonomial U W π := by
      apply sum_congr rfl
      intro π hπ
      rw [congrFun (permMonomial_reindex σ U W) π]
    rw [hk]
  have hin (S T U W : OrderedTuple (s+t) n) :
      G S T U W =
      if orderedTuplePairSupport R V ⊆ orderedTuplePairSupport S T then
        if orderedTuplePairSupport R V ⊆ orderedTuplePairSupport U W then G S T U W else 0 else 0 := by
    by_cases h : orderedTuplePairSupport S T ∩ orderedTuplePairSupport U W=orderedTuplePairSupport R V
    · have hL : orderedTuplePairSupport R V ⊆ orderedTuplePairSupport S T := by
        rw [← h]
        exact inter_subset_left
      have hR : orderedTuplePairSupport R V ⊆ orderedTuplePairSupport U W := by
        rw [← h]
        exact inter_subset_right
      rw [ite_eq_left hL,ite_eq_left hR]
    · simp only [G,ite_eq_right h,mul_zero,ite_self]
  have hprefix :
      (∑ S : OrderedTuple (s+t) n, ∑ T : OrderedTuple (s+t) n,
        ∑ U : OrderedTuple (s+t) n, ∑ W : OrderedTuple (s+t) n, G S T U W) =
      (((s+t).descFactorial s : ℝ)^2) *
        ∑ I : OrderedTuple t (n-s), ∑ J : OrderedTuple t (n-s),
          ∑ U : OrderedTuple t (n-s), ∑ W : OrderedTuple t (n-s),
            G (coefficientRestrictionTuple R I) (coefficientRestrictionTuple V J)
              (coefficientRestrictionTuple R U) (coefficientRestrictionTuple V W) := by
    calc
      _ = ∑ S : OrderedTuple (s+t) n, ∑ T : OrderedTuple (s+t) n,
          ∑ U : OrderedTuple (s+t) n, ∑ W : OrderedTuple (s+t) n,
            if orderedTuplePairSupport R V ⊆ orderedTuplePairSupport S T then
              if orderedTuplePairSupport R V ⊆ orderedTuplePairSupport U W then G S T U W else 0 else 0 := by
        apply sum_congr rfl
        intro S hS
        apply sum_congr rfl
        intro T hT
        apply sum_congr rfl
        intro U hU
        apply sum_congr rfl
        intro W hW
        exact hin S T U W
      _ = _ := by
        simp only [sum_ite_irrel,sum_const_zero]
        simpa only [pow_two] using sum_pairSupport_joint_prefix_reindex G hleft hright R V
  change (∑ S : OrderedTuple (s+t) n, ∑ T : OrderedTuple (s+t) n,
    ∑ U : OrderedTuple (s+t) n, ∑ W : OrderedTuple (s+t) n, G S T U W) = _
  rw [hprefix]
  dsimp only [G]
  simp_rw [sum_permMonomial_inter_prefix]
  let b := coefficientRestriction a R V
  have hsub (I J : OrderedTuple t (n-s)) :
      (∑ U : OrderedTuple t (n-s), ∑ W : OrderedTuple t (n-s), b I J * b U W *
        (if (∀ i, U.val i ∉ univ.image I.val) then
          ∑ ρ : Equiv.Perm (Fin (n-s)), permMonomial I J ρ * permMonomial U W ρ else 0)) =
      b I J * ∑ U : {U : OrderedTuple t (n-s) // ∀ i, U.val i ∉ univ.image I.val},
        ∑ W : OrderedTuple t (n-s), b U.val W *
          ∑ ρ : Equiv.Perm (Fin (n-s)), permMonomial I J ρ * permMonomial U.val W ρ := by
    have hs :
        (∑ U ∈ univ.filter (fun U : OrderedTuple t (n-s) => ∀ i, U.val i ∉ univ.image I.val),
          ∑ W : OrderedTuple t (n-s), b U W *
            ∑ ρ : Equiv.Perm (Fin (n-s)), permMonomial I J ρ * permMonomial U W ρ) =
        ∑ U : {U : OrderedTuple t (n-s) // ∀ i, U.val i ∉ univ.image I.val},
          ∑ W : OrderedTuple t (n-s), b U.val W *
            ∑ ρ : Equiv.Perm (Fin (n-s)), permMonomial I J ρ * permMonomial U.val W ρ :=
      sum_subtype (p := fun U : OrderedTuple t (n-s) => ∀ i, U.val i ∉ univ.image I.val)
        (univ.filter (fun U : OrderedTuple t (n-s) => ∀ i, U.val i ∉ univ.image I.val))
        (by intro U; simp) (fun U => ∑ W : OrderedTuple t (n-s), b U W *
          ∑ ρ : Equiv.Perm (Fin (n-s)), permMonomial I J ρ * permMonomial U W ρ)
    rw [← hs,sum_filter,mul_sum]
    apply sum_congr rfl
    intro U hU
    by_cases h : ∀ i, U.val i ∉ univ.image I.val
    · simp only [ite_eq_left h,mul_sum,mul_assoc]
    · simp only [ite_eq_right h,mul_zero,sum_const_zero]
  have hsum :
      (∑ I : OrderedTuple t (n-s), ∑ J : OrderedTuple t (n-s),
        ∑ U : OrderedTuple t (n-s), ∑ W : OrderedTuple t (n-s), b I J * b U W *
          (if (∀ i, U.val i ∉ univ.image I.val) then
            ∑ ρ : Equiv.Perm (Fin (n-s)), permMonomial I J ρ * permMonomial U W ρ else 0)) =
      (Nat.factorial ((n-s)-(t+t)) : ℝ) *
        ∑ A : Finset (Fin (n-s)), ∑ B : Finset (Fin (n-s)),
          (∑ I : OrderedTuple t (n-s), ∑ J : OrderedTuple t (n-s),
            if univ.image I.val=A ∧ univ.image J.val=B then b I J else 0)^2 := by
    simp_rw [hsub]
    exact disjoint_permutation_gram_eq_support_sq b (isNormalizedArray_coefficientRestriction a ha R V)
  change (((s+t).descFactorial s : ℝ)^2) *
    (∑ I : OrderedTuple t (n-s), ∑ J : OrderedTuple t (n-s),
      ∑ U : OrderedTuple t (n-s), ∑ W : OrderedTuple t (n-s), b I J * b U W *
        (if (∀ i, U.val i ∉ univ.image I.val) then
          ∑ ρ : Equiv.Perm (Fin (n-s)), permMonomial I J ρ * permMonomial U W ρ else 0)) = _
  rw [hsum]
  ring

/-- The component of the expanded second moment of a normalized array whose matching supports
intersect in exactly the support of `(R, V)` is nonnegative. -/
theorem gram_intersection_prefix_nonneg {s t n : ℕ}
    (a : CoefficientArray (s+t) n) (ha : IsNormalizedArray (s+t) a)
    (R V : OrderedTuple s n) :
    0 ≤ ∑ S : OrderedTuple (s+t) n, ∑ T : OrderedTuple (s+t) n,
      ∑ U : OrderedTuple (s+t) n, ∑ W : OrderedTuple (s+t) n,
        a S T * a U W *
          (if orderedTuplePairSupport S T ∩ orderedTuplePairSupport U W=orderedTuplePairSupport R V then
            ∑ π : Equiv.Perm (Fin n), permMonomial S T π * permMonomial U W π else 0) := by
  rw [gram_intersection_prefix_eq a ha R V]
  positivity

end
end Slice.SymmetricGroup
