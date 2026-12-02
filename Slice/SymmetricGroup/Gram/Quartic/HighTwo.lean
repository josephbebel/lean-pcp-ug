import Slice.SymmetricGroup.Gram.Quartic.HighPart
import Slice.SymmetricGroup.Gram.Quartic.Quadratic
import Slice.SymmetricGroup.Gram.Quartic.Containing
import Slice.SymmetricGroup.Gram.Quartic.TwoHead

/-!
# A degree-four restriction is a linear function plus a part of small energy

For a normalized degree-4 coefficient array `a` and a prefix pair `(R, V)` of size `s`,
`exists_quartic_restriction_high_two_part_le` writes the restriction of
`F_a = coefficientRepresentation a` to the fiber `π(R) = V` as a function of degree at most one
plus a part whose mean square is bounded by the energy of `F_a` and the analytic influence layers of
`a` on one- and two-element sub-prefixes of `(R, V)`.
-/

namespace Slice.SymmetricGroup
open Finset AnalyticContraction
open scoped BigOperators
noncomputable section

/-- If `n - s ≥ 16` and `s ≤ n - s`, the restriction of `F_a` (for a normalized degree-4 array `a`)
to the fiber `π(R) = V` is `U + G` with `G` of degree at most one and the mean square of `U`
bounded by an explicit combination of the mean square of `F_a` on `S_n`, the singleton analytic
influence layers `I^A_{R_i,V_i}` of `a` and its analytic influence layers on two-element
sub-prefixes. `U` collects the layers of degree `2` to `4` of the head-free part, the quadratic and
cubic parts of the one-head part, and the normalized quadratic part of the two-head part
(`exists_quartic_containing_quadratic_top_le`). -/
theorem exists_quartic_restriction_high_two_part_le {s n : ℕ}
    (hn : 16 ≤ n-s) (hs : s ≤ n-s)
    (a : CoefficientArray 4 n) (ha : IsNormalizedArray 4 a) (R V : OrderedTuple s n) :
    ∃ U G : Equiv.Perm (Fin (n-s)) → ℝ,
      G∈permDegreeLE (n-s) 1 ∧
        (∀ π, coefficientRepresentation a (prefixExtendPermutation R V π)=U π+G π) ∧
        (∑ π : Equiv.Perm (Fin (n-s)), U π^2) /
          (Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ) ≤
            6*((((2 : ℝ)^28*(s : ℝ)^2+
                ((2 : ℝ)^37*(s : ℝ)^2)/((n-s : ℕ) : ℝ)+6144+
                (2 : ℝ)^27*(s : ℝ)^3)*
              ((∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π^2) /
                (Fintype.card (Equiv.Perm (Fin n)) : ℝ)))+
              16*(s : ℝ)*∑ i : Fin s, permAnalyticInfluenceLayer (by decide : 1 ≤ 4) a
                (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i))+
              2*(s : ℝ)^2*∑ P : OrderedTuple 2 s, permAnalyticInfluenceLayer (by decide : 2 ≤ 4) a
                ⟨fun q => R.val (P.val q),R.property.comp P.property⟩
                ⟨fun q => V.val (P.val q),V.property.comp P.property⟩) := by
  classical
  let m := n-s
  let N : ℝ := Fintype.card (Equiv.Perm (Fin m))
  have hN : 0 < N := by dsimp [N]; positivity
  have hbalance : n ≤ 2*(n-s) := by omega
  obtain ⟨b,hrep⟩ := exists_isLayeredNormalizedRepresentation 4
    (coefficientRepresentation (coefficientAvoidance a R V))
    (coefficientRepresentation_mem_permDegreeLE _)
  have hb2 := quartic_avoidance_quadratic_layer_le (by omega : 12 ≤ n-s) hs a ha R V b hrep
  have hb3 := quartic_avoidance_cubic_layer_le (by omega : 12 ≤ n-s) hs a ha R V b hrep
  have hb4 := quartic_avoidance_top_layer_le hn hbalance a ha R V b hrep
  let C := coefficientPrefixPart (h := 1) (k := 3) a R V
  obtain ⟨c,hcrep⟩ := exists_isLayeredNormalizedRepresentation 3
    (coefficientRepresentation C) (coefficientRepresentation_mem_permDegreeLE _)
  have hc2 := quartic_containing_cubic_quadratic_layer_le
    (by omega : 12 ≤ n-s) hs a ha R V c hcrep
  obtain ⟨t,Gt,ht,hGt,htrep,ht3⟩ := exists_quartic_containing_cubic_top_le
    (by omega : 12 ≤ n-s) hbalance a ha.coordinateSymmetric R V
  have hCpoint (π : Equiv.Perm (Fin m)) : coefficientRepresentation C π =
      coefficientRepresentation (c 0) π+coefficientRepresentation (c 1) π+
        coefficientRepresentation (c 2) π+coefficientRepresentation (c 3) π := by
    have h := congrFun hcrep.2 π
    simpa only [sum_range_succ,sum_range_zero,Finset.sum_apply,Pi.add_apply,Pi.zero_apply,zero_add] using h
  have h03 := coefficientRepresentation_mixed_degree_sum_eq_zero (by decide : 0<3) (c 0) (c 3) (hcrep.1 3)
  have h13 := coefficientRepresentation_mixed_degree_sum_eq_zero (by decide : 1<3) (c 1) (c 3) (hcrep.1 3)
  have h23 := coefficientRepresentation_mixed_degree_sum_eq_zero (by decide : 2<3) (c 2) (c 3) (hcrep.1 3)
  have hdual : (∑ π : Equiv.Perm (Fin m), coefficientRepresentation C π*coefficientRepresentation (c 3) π) =
      ∑ π : Equiv.Perm (Fin m), coefficientRepresentation (c 3) π^2 := by
    simp_rw [hCpoint,add_mul]
    simp only [sum_add_distrib,← pow_two]
    rw [h03,h13,h23,zero_add,zero_add,zero_add]
  have horth := normalized_representation_orthogonal_lower (by decide : 2<3) (c 3) (hcrep.1 3) Gt hGt
  have hpair : (∑ π : Equiv.Perm (Fin m), coefficientRepresentation t π*coefficientRepresentation (c 3) π) =
      ∑ π : Equiv.Perm (Fin m), coefficientRepresentation (c 3) π^2 := by
    change coefficientRepresentation C=coefficientRepresentation t+Gt at htrep
    rw [htrep] at hdual
    simp only [Pi.add_apply,add_mul,sum_add_distrib] at hdual
    rw [horth,add_zero] at hdual
    exact hdual
  have hc3mass : (∑ π : Equiv.Perm (Fin m), coefficientRepresentation (c 3) π^2) ≤
      ∑ π : Equiv.Perm (Fin m), coefficientRepresentation t π^2 := by
    have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (Equiv.Perm (Fin m)))
      (coefficientRepresentation t) (coefficientRepresentation (c 3))
    rw [hpair] at hcs
    let B : ℝ := ∑ π : Equiv.Perm (Fin m), coefficientRepresentation (c 3) π^2
    have hB : 0 ≤ B := by dsimp [B]; positivity
    change B^2 ≤ _*B at hcs
    change B ≤ _
    by_cases hz : B=0
    · rw [hz]; positivity
    · apply (mul_le_mul_iff_right₀ (lt_of_le_of_ne hB (Ne.symm hz))).mp
      nlinarith only [hcs]
  have hc3 := (div_le_div_of_nonneg_right hc3mass hN.le).trans ht3
  obtain ⟨q,Gq,hq,hGq,hqrep,hq2⟩ := exists_quartic_containing_quadratic_top_le
    (by omega : 8 ≤ n-s) hbalance a ha.coordinateSymmetric R V
  let L (π : Equiv.Perm (Fin m)) : Fin 6 → ℝ :=
    ![coefficientRepresentation (b 2) π,coefficientRepresentation (b 3) π,
      coefficientRepresentation (b 4) π,coefficientRepresentation (c 2) π,
      coefficientRepresentation (c 3) π,coefficientRepresentation q π]
  let U : Equiv.Perm (Fin m) → ℝ := fun π => ∑ i : Fin 6, L π i
  let G : Equiv.Perm (Fin m) → ℝ :=
    (coefficientRepresentation (b 0)+coefficientRepresentation (b 1))+
    (coefficientRepresentation (c 0)+coefficientRepresentation (c 1))+
    (Gq+coefficientRepresentation (coefficientPrefixPart (h := 3) (k := 1) a R V)+
      coefficientRepresentation (coefficientPrefixPart (h := 4) (k := 0) a R V))
  have hmono : permDegreeLE m 0 ≤ permDegreeLE m 1 := by
    apply Submodule.span_mono
    rintro H ⟨j,hj,P,Q,rfl⟩
    exact ⟨j,by omega,P,Q,rfl⟩
  have hG : G∈permDegreeLE m 1 :=
    (permDegreeLE m 1).add_mem
      ((permDegreeLE m 1).add_mem
        ((permDegreeLE m 1).add_mem
          (hmono (coefficientRepresentation_mem_permDegreeLE (b 0)))
          (coefficientRepresentation_mem_permDegreeLE (b 1)))
        ((permDegreeLE m 1).add_mem
          (hmono (coefficientRepresentation_mem_permDegreeLE (c 0)))
          (coefficientRepresentation_mem_permDegreeLE (c 1))))
      ((permDegreeLE m 1).add_mem
        ((permDegreeLE m 1).add_mem hGq (coefficientRepresentation_mem_permDegreeLE _))
        (hmono (coefficientRepresentation_mem_permDegreeLE _)))
  refine ⟨U,G,hG,?_,?_⟩
  · intro π
    rw [quartic_prefix_restriction_eq a ha.coordinateSymmetric R V π]
    have hav := congrFun hrep.2 π
    simp only [sum_range_succ,sum_range_zero,Finset.sum_apply,zero_add] at hav
    have hqpoint := congrFun hqrep π
    simp only [Pi.add_apply] at hqpoint
    rw [hav,hqpoint]
    change _+coefficientRepresentation C π+_+_+_=_
    rw [hCpoint]
    dsimp only [U,L,G,Pi.add_apply]
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ]
    ring
  · have hsq (π : Equiv.Perm (Fin m)) : U π^2 ≤ 6*∑ i : Fin 6, L π i^2 := by
      have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin 6)) (L π) (fun _ => (1 : ℝ))
      simp only [mul_one,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
      norm_num only [Nat.cast_ofNat] at h
      change (∑ i : Fin 6, L π i)^2 ≤ _
      nlinarith only [h]
    simp only [L,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ] at hsq
    have hsum := sum_le_sum (fun π (hπ : π ∈ (univ : Finset (Equiv.Perm (Fin m)))) => hsq π)
    simp only [sum_add_distrib,← mul_sum,mul_add] at hsum
    have hdiv := div_le_div_of_nonneg_right hsum hN.le
    simp only [add_div,mul_div_assoc,sum_const_zero,mul_zero,add_zero] at hdiv
    change _/N ≤ _ at hb2 hb3 hb4 hc2 hc3 hq2 ⊢
    nlinarith only [hdiv,hb2,hb3,hb4,hc2,hc3,hq2]

end
end Slice.SymmetricGroup
