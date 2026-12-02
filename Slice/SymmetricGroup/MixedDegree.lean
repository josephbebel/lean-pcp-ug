import Slice.SymmetricGroup.GramLowerBound

/-!
# Normalized layers are orthogonal to lower degree

A normalized coefficient representation of degree `e` is orthogonal, in `L²(S_n)`, to every
function of degree less than `e`. As in the Gram computation of `GramLowerBound`, expand the
product moment of a degree-`d` and a degree-`e` representation (`d < e`) and partition its terms
by the intersection of the two matching supports. After using the normalization of the larger
array at both source and target, each component would require an injective `e`-tail to lie
inside a smaller support, so it vanishes (`mixed_gram_intersection_sum_eq_zero`). This gives
orthogonality to coordinate-symmetric lower arrays; symmetrizing an arbitrary lower array
multiplies its representation by a nonzero factorial, which extends the result to all lower
arrays (`coefficientRepresentation_mixed_degree_sum_eq_zero`) and hence to the whole space of
functions of degree at most `d` (`normalized_representation_orthogonal_lower`). In particular
the sum of a normalized degree-`d` layer over the permutations sending a shorter prefix `R` to
`V` vanishes (`normalized_conditional_sum_eq_zero`).

This is Claim 6.4 of Filmus–Kindler–Lifshitz–Minzer, *Hypercontractivity on the symmetric
group*, together with the Parseval-type computation of its §6.2.
-/

namespace Slice.SymmetricGroup

open Finset
open scoped BigOperators

noncomputable section

/-- If `t < u` and `b` is a normalized degree-`u` array, the sum of `b U W` over the `u`-tuples
`U` avoiding the support of `I` and `W` avoiding the support of `J` (both `t`-tuples) is zero. -/
theorem normalized_outside_smaller_support_eq_zero {t u n : ℕ} (htu : t<u)
    (b : CoefficientArray u n) (hb : IsNormalizedArray u b) (I J : OrderedTuple t n) :
    (∑ U : {U : OrderedTuple u n // ∀ i, U.val i ∉ univ.image I.val},
      ∑ W : {W : OrderedTuple u n // ∀ i, W.val i ∉ univ.image J.val}, b U.val W.val) = 0 := by
  classical
  rw [normalized_outside_pair_sum_eq_inside b hb
    (fun i => i∈univ.image I.val) (fun i => i∈univ.image J.val)]
  apply sum_eq_zero
  intro U hU
  have hs : univ.image U.val.val ⊆ univ.image I.val :=
    image_subset_iff.mpr (fun i _ => U.property i)
  have hc := card_le_card hs
  simp only [card_image_of_injective _ U.val.property,card_image_of_injective _ I.property,
    card_univ,Fintype.card_fin] at hc
  omega

/-- If `t < u` and `b` is normalized of degree `u`, the part of the product moment of a degree-`t`
array `a` (arbitrary) with `b` coming from terms whose source tuples have disjoint supports is
zero. -/
theorem disjoint_mixed_permutation_gram_eq_zero {t u n : ℕ} (htu : t<u)
    (a : CoefficientArray t n) (b : CoefficientArray u n) (hb : IsNormalizedArray u b) :
    (∑ I : OrderedTuple t n, ∑ J : OrderedTuple t n, a I J *
      ∑ U : {U : OrderedTuple u n // ∀ i, U.val i ∉ univ.image I.val},
        ∑ W : OrderedTuple u n, b U.val W *
          ∑ π : Equiv.Perm (Fin n), permMonomial I J π * permMonomial U.val W π) = 0 := by
  classical
  have hpoint (I J : OrderedTuple t n) :
      (∑ U : {U : OrderedTuple u n // ∀ i, U.val i ∉ univ.image I.val},
        ∑ W : OrderedTuple u n, b U.val W *
          ∑ π : Equiv.Perm (Fin n), permMonomial I J π * permMonomial U.val W π) = 0 := by
    calc
      _ = (Nat.factorial (n-(t+u)) : ℝ) *
          ∑ U : {U : OrderedTuple u n // ∀ i, U.val i ∉ univ.image I.val},
            ∑ W : {W : OrderedTuple u n // ∀ i, W.val i ∉ univ.image J.val}, b U.val W.val := by
        rw [mul_sum]
        apply sum_congr rfl
        intro U hU
        exact sum_disjoint_target_gram b I J U.val U.property
      _ = 0 := by rw [normalized_outside_smaller_support_eq_zero htu b hb I J,mul_zero]
  simp only [hpoint,mul_zero,sum_const_zero]

/-- If `t < u`, `a` is a coordinate-symmetric degree-`(s+t)` array and `b` a normalized
degree-`(s+u)` array, the component of their product moment whose two matching supports
intersect in exactly the support of the prefix pair `(R, V)` is zero. -/
theorem mixed_gram_intersection_prefix_eq_zero {s t u n : ℕ} (htu : t<u)
    (a : CoefficientArray (s+t) n) (ha : IsCoordinateSymmetric a)
    (b : CoefficientArray (s+u) n) (hb : IsNormalizedArray (s+u) b)
    (R V : OrderedTuple s n) :
    (∑ S : OrderedTuple (s+t) n, ∑ T : OrderedTuple (s+t) n,
      ∑ U : OrderedTuple (s+u) n, ∑ W : OrderedTuple (s+u) n,
        a S T * b U W *
          (if orderedTuplePairSupport S T ∩ orderedTuplePairSupport U W=orderedTuplePairSupport R V then
            ∑ π : Equiv.Perm (Fin n), permMonomial S T π * permMonomial U W π else 0)) = 0 := by
  classical
  let G : OrderedTuple (s+t) n → OrderedTuple (s+t) n →
      OrderedTuple (s+u) n → OrderedTuple (s+u) n → ℝ := fun S T U W =>
    a S T * b U W *
      (if orderedTuplePairSupport S T ∩ orderedTuplePairSupport U W=orderedTuplePairSupport R V then
        ∑ π : Equiv.Perm (Fin n), permMonomial S T π * permMonomial U W π else 0)
  have hsym := ha
  have hsymb := isCoordinateSymmetric_of_isNormalizedArray b hb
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
    rw [hsymb σ U W,orderedTuplePairSupport_reindex]
    have hk : (∑ π : Equiv.Perm (Fin n),
        permMonomial S T π * permMonomial (orderedTupleReindex σ U) (orderedTupleReindex σ W) π) =
        ∑ π : Equiv.Perm (Fin n), permMonomial S T π * permMonomial U W π := by
      apply sum_congr rfl
      intro π hπ
      rw [congrFun (permMonomial_reindex σ U W) π]
    rw [hk]
  have hin (S T : OrderedTuple (s+t) n) (U W : OrderedTuple (s+u) n) :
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
        ∑ U : OrderedTuple (s+u) n, ∑ W : OrderedTuple (s+u) n, G S T U W) =
      ((s+t).descFactorial s : ℝ)*((s+u).descFactorial s : ℝ) *
        ∑ I : OrderedTuple t (n-s), ∑ J : OrderedTuple t (n-s),
          ∑ U : OrderedTuple u (n-s), ∑ W : OrderedTuple u (n-s),
            G (coefficientRestrictionTuple R I) (coefficientRestrictionTuple V J)
              (coefficientRestrictionTuple R U) (coefficientRestrictionTuple V W) := by
    calc
      _ = ∑ S : OrderedTuple (s+t) n, ∑ T : OrderedTuple (s+t) n,
          ∑ U : OrderedTuple (s+u) n, ∑ W : OrderedTuple (s+u) n,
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
        exact sum_pairSupport_joint_prefix_reindex G hleft hright R V
  change (∑ S : OrderedTuple (s+t) n, ∑ T : OrderedTuple (s+t) n,
    ∑ U : OrderedTuple (s+u) n, ∑ W : OrderedTuple (s+u) n, G S T U W) = _
  rw [hprefix]
  dsimp only [G]
  simp_rw [sum_permMonomial_inter_prefix]
  let aR := coefficientRestriction a R V
  let bR := coefficientRestriction b R V
  have hsub (I J : OrderedTuple t (n-s)) :
      (∑ U : OrderedTuple u (n-s), ∑ W : OrderedTuple u (n-s), aR I J * bR U W *
        (if (∀ i, U.val i ∉ univ.image I.val) then
          ∑ ρ : Equiv.Perm (Fin (n-s)), permMonomial I J ρ * permMonomial U W ρ else 0)) =
      aR I J * ∑ U : {U : OrderedTuple u (n-s) // ∀ i, U.val i ∉ univ.image I.val},
        ∑ W : OrderedTuple u (n-s), bR U.val W *
          ∑ ρ : Equiv.Perm (Fin (n-s)), permMonomial I J ρ * permMonomial U.val W ρ := by
    have hs :
        (∑ U ∈ univ.filter (fun U : OrderedTuple u (n-s) => ∀ i, U.val i ∉ univ.image I.val),
          ∑ W : OrderedTuple u (n-s), bR U W *
            ∑ ρ : Equiv.Perm (Fin (n-s)), permMonomial I J ρ * permMonomial U W ρ) =
        ∑ U : {U : OrderedTuple u (n-s) // ∀ i, U.val i ∉ univ.image I.val},
          ∑ W : OrderedTuple u (n-s), bR U.val W *
            ∑ ρ : Equiv.Perm (Fin (n-s)), permMonomial I J ρ * permMonomial U.val W ρ :=
      sum_subtype (p := fun U : OrderedTuple u (n-s) => ∀ i, U.val i ∉ univ.image I.val)
        (univ.filter (fun U : OrderedTuple u (n-s) => ∀ i, U.val i ∉ univ.image I.val))
        (by intro U; simp) (fun U => ∑ W : OrderedTuple u (n-s), bR U W *
          ∑ ρ : Equiv.Perm (Fin (n-s)), permMonomial I J ρ * permMonomial U W ρ)
    rw [← hs,sum_filter,mul_sum]
    apply sum_congr rfl
    intro U hU
    by_cases h : ∀ i, U.val i ∉ univ.image I.val
    · simp only [ite_eq_left h,mul_sum,mul_assoc]
    · simp only [ite_eq_right h,mul_zero,sum_const_zero]
  have hzero :
      (∑ I : OrderedTuple t (n-s), ∑ J : OrderedTuple t (n-s),
        ∑ U : OrderedTuple u (n-s), ∑ W : OrderedTuple u (n-s), aR I J * bR U W *
          (if (∀ i, U.val i ∉ univ.image I.val) then
            ∑ ρ : Equiv.Perm (Fin (n-s)), permMonomial I J ρ * permMonomial U W ρ else 0)) = 0 := by
    simp_rw [hsub]
    exact disjoint_mixed_permutation_gram_eq_zero htu aR bR (isNormalizedArray_coefficientRestriction b hb R V)
  change (((s+t).descFactorial s : ℝ)*((s+u).descFactorial s : ℝ)) *
    (∑ I : OrderedTuple t (n-s), ∑ J : OrderedTuple t (n-s),
      ∑ U : OrderedTuple u (n-s), ∑ W : OrderedTuple u (n-s), aR I J * bR U W *
        (if (∀ i, U.val i ∉ univ.image I.val) then
          ∑ ρ : Equiv.Perm (Fin (n-s)), permMonomial I J ρ * permMonomial U W ρ else 0)) = 0
  rw [hzero,mul_zero]

/-- If `d < e`, `a` is coordinate-symmetric of degree `d` and `b` normalized of degree `e`, then for
every set `C` of pairs the component of their product moment whose matching supports intersect
in exactly `C` is zero. -/
theorem mixed_gram_intersection_sum_eq_zero {d e n : ℕ} (hde : d<e)
    (a : CoefficientArray d n) (ha : IsCoordinateSymmetric a)
    (b : CoefficientArray e n) (hb : IsNormalizedArray e b) (C : Finset (Fin (n*n))) :
    (∑ S : OrderedTuple d n, ∑ T : OrderedTuple d n,
      ∑ U : OrderedTuple e n, ∑ W : OrderedTuple e n,
        a S T * b U W *
          (if orderedTuplePairSupport S T ∩ orderedTuplePairSupport U W=C then
            ∑ π : Equiv.Perm (Fin n), permMonomial S T π * permMonomial U W π else 0)) = 0 := by
  classical
  by_cases hex : ∃ S T : OrderedTuple d n, C ⊆ orderedTuplePairSupport S T
  · obtain ⟨S,T,hC⟩ := hex
    have hle : C.card≤d := by
      have h := card_le_card hC
      rw [orderedTuplePairSupport_card] at h
      exact h
    obtain ⟨R,V,hRV⟩ := exists_orderedTuplePairSupport_eq_of_subset S T C hC
    have hle' : C.card≤e := by omega
    obtain ⟨t,hd⟩ := Nat.exists_eq_add_of_le hle
    obtain ⟨u,he⟩ := Nat.exists_eq_add_of_le hle'
    subst d
    subst e
    simpa only [hRV] using mixed_gram_intersection_prefix_eq_zero (by omega : t<u) a ha b hb R V
  · apply sum_eq_zero
    intro S hS
    apply sum_eq_zero
    intro T hT
    apply sum_eq_zero
    intro U hU
    apply sum_eq_zero
    intro W hW
    have hnot : ¬(orderedTuplePairSupport S T ∩ orderedTuplePairSupport U W=C) := by
      intro h
      apply hex
      refine ⟨S,T,?_⟩
      rw [← h]
      exact inter_subset_left
    rw [ite_eq_right hnot,mul_zero]

/-- Expansion of `∑_π f_a(π) f_b(π)`, for representations of possibly different degrees, as the
sum over all index pairs of `a S T · b U W` times the pairing of the monomials. -/
theorem coefficient_product_moment_expansion {d e n : ℕ}
    (a : CoefficientArray d n) (b : CoefficientArray e n) :
    (∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π * coefficientRepresentation b π) =
    ∑ S : OrderedTuple d n, ∑ T : OrderedTuple d n,
      ∑ U : OrderedTuple e n, ∑ W : OrderedTuple e n,
        a S T * b U W * ∑ π : Equiv.Perm (Fin n), permMonomial S T π * permMonomial U W π := by
  classical
  have hp (π : Equiv.Perm (Fin n)) :
      coefficientRepresentation a π * coefficientRepresentation b π =
      ∑ S : OrderedTuple d n, ∑ T : OrderedTuple d n,
        ∑ U : OrderedTuple e n, ∑ W : OrderedTuple e n,
          a S T * b U W * (permMonomial S T π * permMonomial U W π) := by
    unfold coefficientRepresentation
    simp only [sum_mul]
    simp only [mul_sum]
    apply sum_congr rfl
    intro S hS
    apply sum_congr rfl
    intro T hT
    apply sum_congr rfl
    intro U hU
    apply sum_congr rfl
    intro W hW
    ring
  simp_rw [hp]
  rw [sum_comm]
  apply sum_congr rfl
  intro S hS
  rw [sum_comm]
  apply sum_congr rfl
  intro T hT
  rw [sum_comm]
  apply sum_congr rfl
  intro U hU
  rw [sum_comm]
  apply sum_congr rfl
  intro W hW
  rw [mul_sum]

/-- If `d < e`, a coordinate-symmetric degree-`d` representation is orthogonal to a normalized
degree-`e` representation. -/
theorem mixed_moment_eq_zero_of_coordinateSymmetric {d e n : ℕ} (hde : d<e)
    (a : CoefficientArray d n) (ha : IsCoordinateSymmetric a)
    (b : CoefficientArray e n) (hb : IsNormalizedArray e b) :
    (∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π * coefficientRepresentation b π) = 0 := by
  classical
  let X := (OrderedTuple d n × OrderedTuple d n) × (OrderedTuple e n × OrderedTuple e n)
  let g : X → Finset (Fin (n*n)) := fun x =>
    orderedTuplePairSupport x.1.1 x.1.2 ∩ orderedTuplePairSupport x.2.1 x.2.2
  let f : X → ℝ := fun x => a x.1.1 x.1.2 * b x.2.1 x.2.2 *
    ∑ π : Equiv.Perm (Fin n), permMonomial x.1.1 x.1.2 π * permMonomial x.2.1 x.2.2 π
  have hflat : (∑ x : X, f x) = 0 := by
    rw [← sum_fiberwise univ g f]
    apply sum_eq_zero
    intro C hC
    rw [sum_filter]
    simpa only [f,g,X,Fintype.sum_prod_type,mul_ite,mul_zero] using
      mixed_gram_intersection_sum_eq_zero hde a ha b hb C
  rw [coefficient_product_moment_expansion]
  simpa only [f,X,Fintype.sum_prod_type] using hflat

/-- If `d < e`, every degree-`d` coefficient representation is orthogonal to a normalized degree-`e`
representation. -/
theorem coefficientRepresentation_mixed_degree_sum_eq_zero {d e n : ℕ} (hde : d<e)
    (a : CoefficientArray d n) (b : CoefficientArray e n) (hb : IsNormalizedArray e b) :
    (∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π * coefficientRepresentation b π) = 0 := by
  have h := mixed_moment_eq_zero_of_coordinateSymmetric hde (coordinateSymmetrize a)
    (coordinateSymmetrize_isCoordinateSymmetric a) b hb
  have hc : (Fintype.card (Equiv.Perm (Fin d)) : ℝ)≠0 := by positivity
  simp only [coefficientRepresentation_coordinateSymmetrize_eq,Pi.smul_apply,smul_eq_mul,
    mul_assoc,← mul_sum] at h
  exact (mul_eq_zero.mp h).resolve_left hc

/-- If `d < e`, a normalized degree-`e` representation is orthogonal to every function of degree at
most `d`. -/
theorem normalized_representation_orthogonal_lower {d e n : ℕ} (hde : d<e)
    (b : CoefficientArray e n) (hb : IsNormalizedArray e b)
    (F : Equiv.Perm (Fin n) → ℝ) (hF : F∈permDegreeLE n d) :
    (∑ π : Equiv.Perm (Fin n), F π * coefficientRepresentation b π) = 0 := by
  classical
  let L : (Equiv.Perm (Fin n) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun F => ∑ π : Equiv.Perm (Fin n), F π * coefficientRepresentation b π
      map_add' := by intro F G; simp only [Pi.add_apply,add_mul,sum_add_distrib]
      map_smul' := by
        intro c F
        simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc,mul_sum] }
  have hspan : permDegreeLE n d ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro F ⟨k,hkd,S,T,rfl⟩
    change (∑ π : Equiv.Perm (Fin n), permMonomial S T π * coefficientRepresentation b π) = 0
    simpa only [coefficientRepresentation_unitCoefficientArray] using
      coefficientRepresentation_mixed_degree_sum_eq_zero (by omega : k<e) (unitCoefficientArray S T) b hb
  exact hspan hF

/-- If `s < d` and `b` is normalized of degree `d`, the sum of `coefficientRepresentation b` over
the permutations sending the `s`-tuple `R` to `V` is zero. -/
theorem normalized_conditional_sum_eq_zero {s d n : ℕ} (hsd : s<d)
    (b : CoefficientArray d n) (hb : IsNormalizedArray d b) (R V : OrderedTuple s n) :
    (∑ π ∈ univ.filter (fun π : Equiv.Perm (Fin n) => ∀ i, π (R.val i)=V.val i),
      coefficientRepresentation b π) = 0 := by
  classical
  have h := coefficientRepresentation_mixed_degree_sum_eq_zero hsd (unitCoefficientArray R V) b hb
  simpa only [coefficientRepresentation_unitCoefficientArray,permMonomial,ite_mul,one_mul,zero_mul,
    ← sum_filter] using h

end
end Slice.SymmetricGroup
