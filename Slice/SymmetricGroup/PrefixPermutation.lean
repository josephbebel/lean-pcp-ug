import Slice.SymmetricGroup.PrefixPlacement
import Slice.SymmetricGroup.RestrictionAmplification

/-!
# The fibre `π(R) = V` as the permutation group of the remaining coordinates

For ordered `s`-tuples `R` and `V`, the increasing enumerations of the complements of `R` and `V`
identify the set of permutations `π` of `Fin n` with `π(R) = V` with the permutations of
`Fin (n-s)` (`prefixPermutationEquiv`). Under this bijection the conditional second moment
`permCondSq F R V` is a uniform mean over `S_{n-s}`, and monomials extended by `(R, V)` become
monomials on the remaining coordinates. For a coordinate-symmetric array, the part of the
representation whose monomials contain all pairs of `(R, V)` equals `(s+t).descFactorial s` times
the representation of the restricted array `coefficientRestriction a R V`
(`prefix_containing_representation_eq`); the other terms of the restricted function are not
treated here.
-/

namespace Slice.SymmetricGroup

open Finset
open scoped BigOperators

noncomputable section

/-- The bijection `Fin s ⊕ Fin (n-s) ≃ Fin n` sending `inl i` to `R i` and `inr j` to the `j`-th
element, in increasing order, of the complement of the image of `R`. -/
def orderedTupleSumEquiv {s n : ℕ} (R : OrderedTuple s n) :
    Fin s ⊕ Fin (n-s) ≃ Fin n := by
  let f : Fin s ⊕ Fin (n-s) → Fin n :=
    Sum.elim R.val (orderedTupleEmbeddingComplement ⟨R.val,R.property⟩)
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      cases x with
      | inl i =>
        cases y with
        | inl j => exact congrArg Sum.inl (R.property h)
        | inr j =>
          exact False.elim (orderedTupleEmbeddingComplement_mem ⟨R.val,R.property⟩ j
            (mem_image.mpr ⟨i,mem_univ i,h⟩))
      | inr i =>
        cases y with
        | inl j =>
          exact False.elim (orderedTupleEmbeddingComplement_mem ⟨R.val,R.property⟩ i
            (mem_image.mpr ⟨j,mem_univ j,h.symm⟩))
        | inr j =>
          exact congrArg Sum.inr ((orderedTupleEmbeddingComplement ⟨R.val,R.property⟩).injective h)
    · intro x
      by_cases hx : x∈univ.image R.val
      · obtain ⟨i,hi,hix⟩ := mem_image.mp hx
        exact ⟨Sum.inl i,hix⟩
      · let y : {i : Fin n // i∉univ.image R.val} := ⟨x,hx⟩
        refine ⟨Sum.inr ((orderedTupleComplementEquiv R).symm y),?_⟩
        exact congrArg Subtype.val ((orderedTupleComplementEquiv R).apply_symm_apply y)
  exact Equiv.ofBijective f hf

/-- `orderedTupleSumEquiv R (inl i) = R i`. -/
theorem orderedTupleSumEquiv_inl {s n : ℕ} (R : OrderedTuple s n) (i : Fin s) :
    orderedTupleSumEquiv R (Sum.inl i) = R.val i := rfl

/-- `orderedTupleSumEquiv R (inr j)` is the `j`-th element of the complement of `R`. -/
theorem orderedTupleSumEquiv_inr {s n : ℕ} (R : OrderedTuple s n) (j : Fin (n-s)) :
    orderedTupleSumEquiv R (Sum.inr j) =
      orderedTupleEmbeddingComplement ⟨R.val,R.property⟩ j := rfl

/-- The permutation of `Fin n` that sends `R i` to `V i` and acts on the complement of `R` as `ρ`,
identifying both complements with `Fin (n-s)` in increasing order. -/
def prefixExtendPermutation {s n : ℕ} (R V : OrderedTuple s n)
    (ρ : Equiv.Perm (Fin (n-s))) : Equiv.Perm (Fin n) :=
  (orderedTupleSumEquiv R).symm.trans
    ((Equiv.sumCongr (Equiv.refl (Fin s)) ρ).trans (orderedTupleSumEquiv V))

/-- `prefixExtendPermutation R V ρ` sends `R i` to `V i`. -/
theorem prefixExtendPermutation_prefix {s n : ℕ} (R V : OrderedTuple s n)
    (ρ : Equiv.Perm (Fin (n-s))) (i : Fin s) :
    prefixExtendPermutation R V ρ (R.val i) = V.val i := by
  have h := (orderedTupleSumEquiv R).symm_apply_apply (Sum.inl i)
  rw [orderedTupleSumEquiv_inl] at h
  simp only [prefixExtendPermutation,Equiv.trans_apply,h,Equiv.sumCongr_apply,
    Sum.map_inl,Equiv.refl_apply,orderedTupleSumEquiv_inl]

/-- `prefixExtendPermutation R V ρ` maps the `j`-th element of the complement of `R` to the
`ρ j`-th element of the complement of `V`. -/
theorem prefixExtendPermutation_complement {s n : ℕ} (R V : OrderedTuple s n)
    (ρ : Equiv.Perm (Fin (n-s))) (j : Fin (n-s)) :
    prefixExtendPermutation R V ρ (orderedTupleEmbeddingComplement ⟨R.val,R.property⟩ j) =
      orderedTupleEmbeddingComplement ⟨V.val,V.property⟩ (ρ j) := by
  have h := (orderedTupleSumEquiv R).symm_apply_apply (Sum.inr j)
  rw [orderedTupleSumEquiv_inr] at h
  simp only [prefixExtendPermutation,Equiv.trans_apply,h,Equiv.sumCongr_apply,
    Sum.map_inr,orderedTupleSumEquiv_inr]

/-- The bijection between `S_{n-s}` and the permutations of `Fin n` sending `R` to `V`, given by
`prefixExtendPermutation`. -/
def prefixPermutationEquiv {s n : ℕ} (R V : OrderedTuple s n) :
    Equiv.Perm (Fin (n-s)) ≃ permConstraintFiber R V := by
  let f : Equiv.Perm (Fin (n-s)) → permConstraintFiber R V :=
    fun ρ => ⟨prefixExtendPermutation R V ρ,prefixExtendPermutation_prefix R V ρ⟩
  have hinj : Function.Injective f := by
    intro ρ τ h
    apply Equiv.ext
    intro j
    have hh := congrArg
      (fun π : permConstraintFiber R V => π.val (orderedTupleEmbeddingComplement ⟨R.val,R.property⟩ j)) h
    simp only [f,prefixExtendPermutation_complement] at hh
    exact (orderedTupleEmbeddingComplement ⟨V.val,V.property⟩).injective hh
  apply Equiv.ofBijective f
  apply (Fintype.bijective_iff_injective_and_card f).mpr
  refine ⟨hinj,?_⟩
  rw [Fintype.card_perm,Fintype.card_fin,card_permConstraintFiber]

/-- A sum over the permutations sending `R` to `V` is a sum over `S_{n-s}` through
`prefixPermutationEquiv`. -/
theorem sum_prefixPermutationEquiv {s n : ℕ} (R V : OrderedTuple s n)
    (F : Equiv.Perm (Fin n) → ℝ) :
    (∑ π : permConstraintFiber R V, F π.val) =
      ∑ ρ : Equiv.Perm (Fin (n-s)), F (prefixExtendPermutation R V ρ) :=
  ((prefixPermutationEquiv R V).sum_comp (fun π => F π.val)).symm

/-- The conditional second moment `permCondSq F R V` is the mean over `ρ ∈ S_{n-s}` of
`F (prefixExtendPermutation R V ρ)²`. -/
theorem permCondSq_eq_prefix_complement_mean {s n : ℕ} (R V : OrderedTuple s n)
    (F : Equiv.Perm (Fin n) → ℝ) :
    permCondSq F R V =
      (∑ ρ : Equiv.Perm (Fin (n-s)), F (prefixExtendPermutation R V ρ)^2) /
        (Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ) := by
  classical
  have hsum :
      (∑ π ∈ univ.filter (fun π : Equiv.Perm (Fin n) => ∀ i, π (R.val i)=V.val i), F π^2) =
        ∑ π : permConstraintFiber R V, F π.val^2 :=
    sum_subtype
      (p := fun π : Equiv.Perm (Fin n) => ∀ i, π (R.val i)=V.val i)
      (univ.filter (fun π : Equiv.Perm (Fin n) => ∀ i, π (R.val i)=V.val i))
      (by intro π; simp) (fun π => F π^2)
  unfold permCondSq
  rw [hsum,sum_prefixPermutationEquiv R V (fun π => F π^2),
    ← Fintype.card_subtype,card_permConstraintFiber,Fintype.card_perm,Fintype.card_fin]

/-- On `prefixExtendPermutation R V ρ`, the monomial of the extended pair `(R ∘ I, V ∘ J)` equals
the monomial of the tail pair `(I, J)` at `ρ`. -/
theorem permMonomial_prefix_complement {s t n : ℕ} (R V : OrderedTuple s n)
    (I J : OrderedTuple t (n-s)) (ρ : Equiv.Perm (Fin (n-s))) :
    permMonomial (coefficientRestrictionTuple R I) (coefficientRestrictionTuple V J)
        (prefixExtendPermutation R V ρ) = permMonomial I J ρ := by
  classical
  have heq :
      (∀ r, prefixExtendPermutation R V ρ ((coefficientRestrictionTuple R I).val r) =
        (coefficientRestrictionTuple V J).val r) ↔ (∀ r, ρ (I.val r)=J.val r) := by
    constructor
    · intro h r
      have hh := h (Fin.natAdd s r)
      simp only [coefficientRestrictionTuple,orderedTupleAppend,Fin.append_right] at hh
      rw [prefixExtendPermutation_complement] at hh
      exact (orderedTupleEmbeddingComplement ⟨V.val,V.property⟩).injective hh
    · intro h r
      refine Fin.addCases ?_ ?_ r
      · intro i
        simpa only [coefficientRestrictionTuple,orderedTupleAppend,Fin.append_left] using
          prefixExtendPermutation_prefix R V ρ i
      · intro i
        simp only [coefficientRestrictionTuple,orderedTupleAppend,Fin.append_right]
        rw [prefixExtendPermutation_complement,h i]
  simp only [permMonomial,heq]

/-- The pairing over `S_n` of two monomials extended by the same prefix pair `(R, V)` equals the
pairing over `S_{n-s}` of the tail monomials. -/
theorem sum_permMonomial_common_prefix_mul {s t u n : ℕ}
    (R V : OrderedTuple s n) (I J : OrderedTuple t (n-s)) (U W : OrderedTuple u (n-s)) :
    (∑ π : Equiv.Perm (Fin n),
      permMonomial (coefficientRestrictionTuple R I) (coefficientRestrictionTuple V J) π *
      permMonomial (coefficientRestrictionTuple R U) (coefficientRestrictionTuple V W) π) =
    ∑ ρ : Equiv.Perm (Fin (n-s)), permMonomial I J ρ * permMonomial U W ρ := by
  classical
  have hfull :
      (∑ π : permConstraintFiber R V,
        permMonomial (coefficientRestrictionTuple R I) (coefficientRestrictionTuple V J) π.val *
        permMonomial (coefficientRestrictionTuple R U) (coefficientRestrictionTuple V W) π.val) =
      ∑ π : Equiv.Perm (Fin n),
        permMonomial (coefficientRestrictionTuple R I) (coefficientRestrictionTuple V J) π *
        permMonomial (coefficientRestrictionTuple R U) (coefficientRestrictionTuple V W) π := by
    apply Fintype.sum_of_injective (fun π => π.val) Subtype.val_injective
    · intro π hπ
      have hprefix : ¬(∀ i, π (R.val i)=V.val i) := by
        intro h
        exact hπ ⟨⟨π,h⟩,rfl⟩
      have hnot : ¬(∀ r, π ((coefficientRestrictionTuple R I).val r) =
          (coefficientRestrictionTuple V J).val r) := by
        intro h
        apply hprefix
        intro i
        simpa only [coefficientRestrictionTuple,orderedTupleAppend,Fin.append_left] using
          h (Fin.castAdd t i)
      simp only [permMonomial,ite_eq_right hnot,zero_mul]
    · intro π
      rfl
  rw [← hfull,sum_prefixPermutationEquiv R V (fun π =>
    permMonomial (coefficientRestrictionTuple R I) (coefficientRestrictionTuple V J) π *
    permMonomial (coefficientRestrictionTuple R U) (coefficientRestrictionTuple V W) π)]
  simp only [permMonomial_prefix_complement]

/-- For a coordinate-symmetric array `a` of degree `s + t`, the part of its representation at
`prefixExtendPermutation R V ρ` whose monomials contain all pairs of `(R, V)` equals
`(s+t).descFactorial s` times the restricted representation at `ρ`. -/
theorem prefix_containing_representation_eq {s t n : ℕ}
    (a : CoefficientArray (s+t) n) (ha : IsCoordinateSymmetric a)
    (R V : OrderedTuple s n) (ρ : Equiv.Perm (Fin (n-s))) :
    (∑ S : OrderedTuple (s+t) n, ∑ T : OrderedTuple (s+t) n,
      if orderedTuplePairSupport R V ⊆ orderedTuplePairSupport S T then
        a S T * permMonomial S T (prefixExtendPermutation R V ρ) else 0) =
    ((s+t).descFactorial s : ℝ) *
      coefficientRepresentation (coefficientRestriction a R V) ρ := by
  classical
  let π := prefixExtendPermutation R V ρ
  have hweight : IsCoordinateSymmetric (fun S T => a S T * permMonomial S T π) := by
    intro σ S T
    dsimp only
    rw [ha σ S T]
    rw [congrFun (permMonomial_reindex σ S T) π]
  have hsum := sum_pairSupport_subset_eq_descFactorial_append (Nat.le_add_right s t)
    (fun S T => a S T * permMonomial S T π) hweight R V
  have htransport (m : ℕ) (hm : m=t) (hkm : s+m=s+t) :
      (∑ IJ : orderedTuplePairRemainder (m := m) R V,
        a (orderedTuplePairRemainderAppend hkm R V IJ).1
          (orderedTuplePairRemainderAppend hkm R V IJ).2 *
        permMonomial (orderedTuplePairRemainderAppend hkm R V IJ).1
          (orderedTuplePairRemainderAppend hkm R V IJ).2 π) =
      ∑ IJ : orderedTuplePairRemainder (m := t) R V,
        a (orderedTuplePairRemainderAppend rfl R V IJ).1
          (orderedTuplePairRemainderAppend rfl R V IJ).2 *
        permMonomial (orderedTuplePairRemainderAppend rfl R V IJ).1
          (orderedTuplePairRemainderAppend rfl R V IJ).2 π := by
    subst m
    rfl
  rw [htransport (s+t-s) (Nat.add_sub_cancel_left s t)
    (Nat.add_sub_of_le (Nat.le_add_right s t))] at hsum
  refine hsum.trans ?_
  congr 1
  have h := (coefficientRestrictionRemainderEquiv (t := t) R V).sum_comp
    (fun IJ => a (orderedTuplePairRemainderAppend rfl R V IJ).1
      (orderedTuplePairRemainderAppend rfl R V IJ).2 *
        permMonomial (orderedTuplePairRemainderAppend rfl R V IJ).1
          (orderedTuplePairRemainderAppend rfl R V IJ).2 π)
  simp only [Fintype.sum_prod_type] at h
  simp_rw [coefficientRestrictionRemainderEquiv_append] at h
  rw [← h]
  unfold coefficientRepresentation
  apply sum_congr rfl
  intro I hI
  apply sum_congr rfl
  intro J hJ
  rw [permMonomial_prefix_complement]
  rfl

end
end Slice.SymmetricGroup
