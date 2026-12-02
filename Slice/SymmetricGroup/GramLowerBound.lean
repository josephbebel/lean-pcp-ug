import Slice.SymmetricGroup.PrefixGram

/-!
# A Gram lower bound for normalized coefficient arrays

Expand the second moment `∑_π (∑_{S,T} a_{S,T} x_{S,T}(π))²` of a normalized degree-`d`
coefficient representation and partition the terms by the intersection of the two matching
supports. Each intersection component is nonnegative (`gram_intersection_sum_nonneg`, from
`gram_intersection_prefix_nonneg`), so the off-diagonal part is nonnegative and the diagonal gives
`d! (n-d)! ∑ a_{S,T}² ≤ ∑_π f(π)²` (`coefficient_gram_lower_bound`). Consequently the weighted
energy `(d!)²/n^d · ∑ a_{S,T}²` is at most `d!` times the mean square
(`coefficient_energy_le_factorial_mean`), and a fixed-prefix layer influence is at most `t!` times
the conditional second moment of the prefix-containing part of the representation
(`permAnalyticInfluenceLayer_le_prefixContaining_mean`). Comparing that part with the whole
restricted function is not done here.

This is the Parseval-type computation behind §6.2 of Filmus–Kindler–Lifshitz–Minzer,
*Hypercontractivity on the symmetric group*.
-/

namespace Slice.SymmetricGroup

open Finset
open scoped BigOperators

noncomputable section

/-- For a normalized array `a` and any set `C` of pairs, the part of the expanded second moment
coming from index pairs whose matching supports intersect in exactly `C` is nonnegative. -/
theorem gram_intersection_sum_nonneg {d n : ℕ}
    (a : CoefficientArray d n) (ha : IsNormalizedArray d a) (C : Finset (Fin (n*n))) :
    0 ≤ ∑ S : OrderedTuple d n, ∑ T : OrderedTuple d n,
      ∑ U : OrderedTuple d n, ∑ W : OrderedTuple d n,
        a S T * a U W *
          (if orderedTuplePairSupport S T ∩ orderedTuplePairSupport U W=C then
            ∑ π : Equiv.Perm (Fin n), permMonomial S T π * permMonomial U W π else 0) := by
  classical
  by_cases hex : ∃ S T : OrderedTuple d n, C ⊆ orderedTuplePairSupport S T
  · obtain ⟨S,T,hC⟩ := hex
    have hle : C.card≤d := by
      have h := card_le_card hC
      rw [orderedTuplePairSupport_card] at h
      exact h
    obtain ⟨R,V,hRV⟩ := exists_orderedTuplePairSupport_eq_of_subset S T C hC
    obtain ⟨t,hd⟩ := Nat.exists_eq_add_of_le hle
    subst d
    simpa only [hRV] using gram_intersection_prefix_nonneg a ha R V
  · apply sum_nonneg
    intro S hS
    apply sum_nonneg
    intro T hT
    apply sum_nonneg
    intro U hU
    apply sum_nonneg
    intro W hW
    have hnot : ¬(orderedTuplePairSupport S T ∩ orderedTuplePairSupport U W=C) := by
      intro h
      apply hex
      refine ⟨S,T,?_⟩
      rw [← h]
      exact inter_subset_left
    rw [ite_eq_right hnot,mul_zero]

/-- Two degree-`d` partial matchings whose supports share `d` pairs have the same support. -/
theorem pairSupport_eq_of_inter_card {d n : ℕ} (S T U W : OrderedTuple d n)
    (h : (orderedTuplePairSupport S T ∩ orderedTuplePairSupport U W).card=d) :
    orderedTuplePairSupport S T=orderedTuplePairSupport U W := by
  have hL : orderedTuplePairSupport S T ∩ orderedTuplePairSupport U W =
      orderedTuplePairSupport S T :=
    eq_of_subset_of_card_le inter_subset_left (by rw [h,orderedTuplePairSupport_card])
  have hR : orderedTuplePairSupport S T ∩ orderedTuplePairSupport U W =
      orderedTuplePairSupport U W :=
    eq_of_subset_of_card_le inter_subset_right (by rw [h,orderedTuplePairSupport_card])
  exact hL.symm.trans hR

/-- For a normalized array `a`, the off-diagonal part of the expanded second moment (terms whose two
matching supports differ) is nonnegative. The proof regroups the terms by the intersection of
the supports and applies `gram_intersection_sum_nonneg`. -/
theorem offDiagonal_coefficient_gram_nonneg {d n : ℕ}
    (a : CoefficientArray d n) (ha : IsNormalizedArray d a) :
    0 ≤ ∑ S : OrderedTuple d n, ∑ T : OrderedTuple d n,
      ∑ U : OrderedTuple d n, ∑ W : OrderedTuple d n,
        a S T * a U W *
          (if orderedTuplePairSupport U W≠orderedTuplePairSupport S T then
            ∑ π : Equiv.Perm (Fin n), permMonomial S T π * permMonomial U W π else 0) := by
  classical
  have hslice (C : Finset (Fin (n*n))) :
      0 ≤ ∑ S : OrderedTuple d n, ∑ T : OrderedTuple d n,
        ∑ U : OrderedTuple d n, ∑ W : OrderedTuple d n,
          a S T * a U W *
            (if orderedTuplePairSupport S T ∩ orderedTuplePairSupport U W=C then
              if orderedTuplePairSupport U W≠orderedTuplePairSupport S T then
                ∑ π : Equiv.Perm (Fin n), permMonomial S T π * permMonomial U W π else 0
            else 0) := by
    by_cases hc : C.card=d
    · have hzero :
        (∑ S : OrderedTuple d n, ∑ T : OrderedTuple d n,
          ∑ U : OrderedTuple d n, ∑ W : OrderedTuple d n,
            a S T * a U W *
              (if orderedTuplePairSupport S T ∩ orderedTuplePairSupport U W=C then
                if orderedTuplePairSupport U W≠orderedTuplePairSupport S T then
                  ∑ π : Equiv.Perm (Fin n), permMonomial S T π * permMonomial U W π else 0
              else 0)) = 0 := by
        apply sum_eq_zero
        intro S hS
        apply sum_eq_zero
        intro T hT
        apply sum_eq_zero
        intro U hU
        apply sum_eq_zero
        intro W hW
        by_cases h : orderedTuplePairSupport S T ∩ orderedTuplePairSupport U W=C
        · have heq := pairSupport_eq_of_inter_card S T U W (by rw [h,hc])
          have hnot : ¬(orderedTuplePairSupport U W≠orderedTuplePairSupport S T) :=
            fun hh => hh heq.symm
          rw [ite_eq_left h,ite_eq_right hnot,mul_zero]
        · rw [ite_eq_right h,mul_zero]
      rw [hzero]
    · have heq :
        (∑ S : OrderedTuple d n, ∑ T : OrderedTuple d n,
          ∑ U : OrderedTuple d n, ∑ W : OrderedTuple d n,
            a S T * a U W *
              (if orderedTuplePairSupport S T ∩ orderedTuplePairSupport U W=C then
                if orderedTuplePairSupport U W≠orderedTuplePairSupport S T then
                  ∑ π : Equiv.Perm (Fin n), permMonomial S T π * permMonomial U W π else 0
              else 0)) =
        ∑ S : OrderedTuple d n, ∑ T : OrderedTuple d n,
          ∑ U : OrderedTuple d n, ∑ W : OrderedTuple d n,
            a S T * a U W *
              (if orderedTuplePairSupport S T ∩ orderedTuplePairSupport U W=C then
                ∑ π : Equiv.Perm (Fin n), permMonomial S T π * permMonomial U W π else 0) := by
        apply sum_congr rfl
        intro S hS
        apply sum_congr rfl
        intro T hT
        apply sum_congr rfl
        intro U hU
        apply sum_congr rfl
        intro W hW
        by_cases h : orderedTuplePairSupport S T ∩ orderedTuplePairSupport U W=C
        · have hne : orderedTuplePairSupport U W≠orderedTuplePairSupport S T := by
            intro he
            apply hc
            rw [← h,he,inter_self,orderedTuplePairSupport_card]
          rw [ite_eq_left h,ite_eq_left h,ite_eq_left hne]
        · rw [ite_eq_right h,ite_eq_right h]
      rw [heq]
      exact gram_intersection_sum_nonneg a ha C
  let X := (OrderedTuple d n × OrderedTuple d n) × (OrderedTuple d n × OrderedTuple d n)
  let g : X → Finset (Fin (n*n)) := fun x =>
    orderedTuplePairSupport x.1.1 x.1.2 ∩ orderedTuplePairSupport x.2.1 x.2.2
  let f : X → ℝ := fun x => a x.1.1 x.1.2 * a x.2.1 x.2.2 *
    (if orderedTuplePairSupport x.2.1 x.2.2≠orderedTuplePairSupport x.1.1 x.1.2 then
      ∑ π : Equiv.Perm (Fin n), permMonomial x.1.1 x.1.2 π * permMonomial x.2.1 x.2.2 π else 0)
  have hflat : 0 ≤ ∑ x : X, f x := by
    rw [← sum_fiberwise univ g f]
    apply sum_nonneg
    intro C hC
    rw [sum_filter]
    simpa only [f,g,X,Fintype.sum_prod_type,mul_ite,mul_zero] using hslice C
  simpa only [f,X,Fintype.sum_prod_type] using hflat

/-- Gram lower bound: for a normalized degree-`d` array `a`,
`d! (n-d)! ∑_{S,T} a_{S,T}² ≤ ∑_π (coefficientRepresentation a π)²`. -/
theorem coefficient_gram_lower_bound {d n : ℕ}
    (a : CoefficientArray d n) (ha : IsNormalizedArray d a) :
    (Nat.factorial d : ℝ) * (Nat.factorial (n-d) : ℝ) *
      (∑ S : OrderedTuple d n, ∑ T : OrderedTuple d n, a S T^2) ≤
    ∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π^2 := by
  classical
  let D : ℝ := ∑ S : OrderedTuple d n, ∑ T : OrderedTuple d n,
    ∑ U : OrderedTuple d n, ∑ W : OrderedTuple d n, a S T * a U W *
      (if orderedTuplePairSupport U W=orderedTuplePairSupport S T then
        ∑ π : Equiv.Perm (Fin n), permMonomial S T π * permMonomial U W π else 0)
  let E : ℝ := ∑ S : OrderedTuple d n, ∑ T : OrderedTuple d n,
    ∑ U : OrderedTuple d n, ∑ W : OrderedTuple d n, a S T * a U W *
      (if orderedTuplePairSupport U W≠orderedTuplePairSupport S T then
        ∑ π : Equiv.Perm (Fin n), permMonomial S T π * permMonomial U W π else 0)
  have hD : D = (Nat.factorial d : ℝ) * (Nat.factorial (n-d) : ℝ) *
      (∑ S : OrderedTuple d n, ∑ T : OrderedTuple d n, a S T^2) := by
    simpa only [D,mul_sum,mul_ite,mul_zero,mul_assoc] using
      diagonal_permutation_gram_eq a (isCoordinateSymmetric_of_isNormalizedArray a ha)
  have hE : 0 ≤ E := offDiagonal_coefficient_gram_nonneg a ha
  have hmoment :
      (∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π^2) =
      ∑ S : OrderedTuple d n, ∑ T : OrderedTuple d n,
        ∑ U : OrderedTuple d n, ∑ W : OrderedTuple d n, a S T * a U W *
          ∑ π : Equiv.Perm (Fin n), permMonomial S T π * permMonomial U W π := by
    simpa only [mul_sum,mul_assoc] using coefficient_secondMoment_expansion a
  have hsplit :
      (∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π^2) = D+E := by
    rw [hmoment]
    dsimp only [D,E]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro S hS
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro T hT
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro U hU
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro W hW
    by_cases h : orderedTuplePairSupport U W=orderedTuplePairSupport S T
    · have hnot : ¬(orderedTuplePairSupport U W≠orderedTuplePairSupport S T) := fun hh => hh h
      rw [ite_eq_left h,ite_eq_right hnot,mul_zero,add_zero]
    · rw [ite_eq_right h,ite_eq_left h,mul_zero,zero_add]
  rw [hsplit,← hD]
  exact le_add_of_nonneg_right hE

/-- For `d ≤ n` and a normalized array `a`, `∑ a_{S,T}²` is at most `n.descFactorial d / d!` times
the mean square of `coefficientRepresentation a`. -/
theorem coefficient_mass_le_secondMoment {d n : ℕ} (hdn : d≤n)
    (a : CoefficientArray d n) (ha : IsNormalizedArray d a) :
    (∑ S : OrderedTuple d n, ∑ T : OrderedTuple d n, a S T^2) ≤
      ((n.descFactorial d : ℝ)/(Nat.factorial d : ℝ)) *
        ((∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π^2) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) := by
  have hcard : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
      (Nat.factorial (n-d) : ℝ) * (n.descFactorial d : ℝ) := by
    rw [Fintype.card_perm,Fintype.card_fin]
    exact_mod_cast (Nat.factorial_mul_descFactorial hdn).symm
  have hdpos : (0 : ℝ)<Nat.factorial d := by positivity
  have hnpos : (0 : ℝ)<Nat.factorial (n-d) := by positivity
  have hfall : (0 : ℝ)<n.descFactorial d := by exact_mod_cast Nat.descFactorial_pos.mpr hdn
  have hlow := coefficient_gram_lower_bound a ha
  have hdiv :
      (∑ S : OrderedTuple d n, ∑ T : OrderedTuple d n, a S T^2) ≤
      (∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π^2) /
        ((Nat.factorial d : ℝ)*(Nat.factorial (n-d) : ℝ)) :=
    (le_div_iff₀ (mul_pos hdpos hnpos)).mpr (by simpa only [mul_comm] using hlow)
  refine hdiv.trans_eq ?_
  rw [hcard]
  field_simp

/-- For `d ≤ n` and a normalized array `a`, the energy `(d!)²/n^d · ∑ a_{S,T}²` used in the paper's
analytic influence is at most `d!` times the mean square of `coefficientRepresentation a`. -/
theorem coefficient_energy_le_factorial_mean {d n : ℕ} (hdn : d≤n)
    (a : CoefficientArray d n) (ha : IsNormalizedArray d a) :
    ((Nat.factorial d : ℝ)^2/(n : ℝ)^d) *
      (∑ S : OrderedTuple d n, ∑ T : OrderedTuple d n, a S T^2) ≤
    (Nat.factorial d : ℝ) *
      ((∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π^2) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) := by
  have hf : (0 : ℝ)<Nat.factorial d := by positivity
  have hn : (0 : ℝ)<(n : ℝ)^d := by
    by_cases h : n=0
    · subst n
      have hd : d=0 := by omega
      subst d
      norm_num
    · positivity
  have hfall : (n.descFactorial d : ℝ)≤(n : ℝ)^d := by
    exact_mod_cast Nat.descFactorial_le_pow n d
  have hratio : (n.descFactorial d : ℝ)/(n : ℝ)^d≤1 := (div_le_one hn).mpr hfall
  let E := (∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π^2) /
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
  have hE : 0≤E := by dsimp only [E]; positivity
  have hlow := mul_le_mul_of_nonneg_left (coefficient_mass_le_secondMoment hdn a ha)
    (show (0 : ℝ)≤(Nat.factorial d : ℝ)^2/(n : ℝ)^d by positivity)
  calc
    _ ≤ ((Nat.factorial d : ℝ)^2/(n : ℝ)^d) *
        (((n.descFactorial d : ℝ)/(Nat.factorial d : ℝ))*E) := hlow
    _ = (Nat.factorial d : ℝ) * ((n.descFactorial d : ℝ)/(n : ℝ)^d)*E := by
      field_simp
    _ ≤ (Nat.factorial d : ℝ)*1*E :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio (le_of_lt hf)) hE
    _ = _ := by rw [mul_one]

/-- For `s < n` and `s + t ≤ n`, the layer influence of a normalized degree-`(s+t)` array at the
prefix pair `(R, V)` is at most `t!` times the conditional second moment, on the permutations
sending `R` to `V`, of the part of the representation whose monomials contain the pairs of
`(R, V)`. -/
theorem permAnalyticInfluenceLayer_le_prefixContaining_mean {s t n : ℕ}
    (hn : s<n) (hdn : s+t≤n) (a : CoefficientArray (s+t) n)
    (ha : IsNormalizedArray (s+t) a) (R V : OrderedTuple s n) :
    permAnalyticInfluenceLayer (Nat.le_add_right s t) a R V ≤
      (Nat.factorial t : ℝ) *
        permCondSq (fun π => ∑ S : OrderedTuple (s+t) n, ∑ T : OrderedTuple (s+t) n,
          if orderedTuplePairSupport R V ⊆ orderedTuplePairSupport S T then
            a S T * permMonomial S T π else 0) R V := by
  classical
  let b := coefficientRestriction a R V
  let E := (∑ ρ : Equiv.Perm (Fin (n-s)), coefficientRepresentation b ρ^2) /
    (Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ)
  let C : Equiv.Perm (Fin n) → ℝ := fun π =>
    ∑ S : OrderedTuple (s+t) n, ∑ T : OrderedTuple (s+t) n,
      if orderedTuplePairSupport R V ⊆ orderedTuplePairSupport S T then
        a S T * permMonomial S T π else 0
  have hcond : permCondSq C R V = (((s+t).descFactorial s : ℝ)^2)*E := by
    rw [permCondSq_eq_prefix_complement_mean]
    have hpoint (ρ : Equiv.Perm (Fin (n-s))) :
        C (prefixExtendPermutation R V ρ) =
          ((s+t).descFactorial s : ℝ)*coefficientRepresentation b ρ :=
      prefix_containing_representation_eq a (isCoordinateSymmetric_of_isNormalizedArray a ha) R V ρ
    simp_rw [hpoint,mul_pow]
    rw [← mul_sum,mul_div_assoc]
  have hfact : (Nat.factorial (s+t) : ℝ)/(Nat.factorial t : ℝ) =
      ((s+t).descFactorial s : ℝ) := by
    have hf : (Nat.factorial t : ℝ)≠0 := by positivity
    apply (div_eq_iff hf).mpr
    exact_mod_cast (by
      simpa only [Nat.add_sub_cancel_left,mul_comm] using
        (Nat.factorial_mul_descFactorial (Nat.le_add_right s t)).symm :
      Nat.factorial (s+t) = (s+t).descFactorial s * Nat.factorial t)
  have henergy := coefficient_energy_le_factorial_mean (by omega : t≤n-s) b
    (isNormalizedArray_coefficientRestriction a ha R V)
  calc
    _ ≤ ((Nat.factorial (s+t) : ℝ)/(Nat.factorial t : ℝ))^2 *
        ((Nat.factorial t : ℝ)^2/((n-s : ℕ) : ℝ)^t *
          ∑ I : OrderedTuple t (n-s), ∑ J : OrderedTuple t (n-s), b I J^2) :=
      permAnalyticInfluenceLayer_le_coefficientRestriction_mass hn a R V
    _ ≤ ((Nat.factorial (s+t) : ℝ)/(Nat.factorial t : ℝ))^2 *
        ((Nat.factorial t : ℝ)*E) :=
      mul_le_mul_of_nonneg_left henergy (sq_nonneg _)
    _ = (Nat.factorial t : ℝ)*permCondSq C R V := by
      rw [hcond,hfact]
      ring

end
end Slice.SymmetricGroup
