import Slice.SymmetricGroup.Gram.Quintic.QuadraticParts
import Slice.SymmetricGroup.Gram.Quintic.HighPart

/-!
# A degree-five restriction is a linear function plus a part of small energy

For a normalized degree-5 coefficient array `a` and a prefix pair `(R, V)` of size `s`,
`exists_quintic_restriction_high_two_part_le` writes the restriction of
`F_a = coefficientRepresentation a` to the fiber `π(R) = V` as a function of degree at most one
plus a part whose mean square is bounded by the energy of `F_a` and the analytic influence layers of
`a` on sub-prefixes of `(R, V)` of size one to three.
-/

open Finset
open scoped BigOperators
noncomputable section
namespace Slice.SymmetricGroup
open AnalyticContraction

/-- If `n - s ≥ 20` and `s ≤ n - s`, the restriction of `F_a` (for a normalized degree-5 array `a`)
to the fiber `π(R) = V` is `U + G` with `G` of degree at most one and the mean square of `U`
bounded by an explicit combination of the mean square of `F_a` on `S_n` and the analytic influence
layers of `a` on sub-prefixes of size one, two and three. `U` is the sum of ten functions: the
layers of degree `2` to `5` of the head-free part, the layers of degree `2` to `4` of the one-head
part, the quadratic and cubic parts of the two-head part, and the normalized quadratic part of the
three-head part (`exists_quintic_containing_quadratic_top_le`). -/
theorem exists_quintic_restriction_high_two_part_le {s n : ℕ}
    (hn : 20 ≤ n-s) (hs : s ≤ n-s)
    (a : CoefficientArray 5 n) (ha : IsNormalizedArray 5 a) (R V : OrderedTuple s n) :
    ∃ U G : Equiv.Perm (Fin (n-s)) → ℝ,
      G∈permDegreeLE (n-s) 1 ∧
        (∀ π, coefficientRepresentation a (prefixExtendPermutation R V π)=U π+G π) ∧
        (∑ π : Equiv.Perm (Fin (n-s)), U π^2)/
          (Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ) ≤
            10*((((2 : ℝ)^43*(s : ℝ)^6)/((n-s : ℕ) : ℝ)^3+
                  ((2 : ℝ)^54*(s : ℝ)^4)/((n-s : ℕ) : ℝ)^2+
                  ((2 : ℝ)^65*(s : ℝ)^2)/((n-s : ℕ) : ℝ)+2^(s+1))*
                ((∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π^2)/
                  (Fintype.card (Equiv.Perm (Fin n)) : ℝ))+
              (((2 : ℝ)^36*(s : ℝ)^5)/((n-s : ℕ) : ℝ)^2+
                  ((2 : ℝ)^46*(s : ℝ)^3)/((n-s : ℕ) : ℝ)+32*(s : ℝ))*
                (∑ i : Fin s, permAnalyticInfluenceLayer (by decide : 1 ≤ 5) a
                  (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i)))+
              (((2 : ℝ)^29*(s : ℝ)^4)/((n-s : ℕ) : ℝ)+8*(s : ℝ)^2)*
                (∑ H : OrderedTuple 2 s, permAnalyticInfluenceLayer (by decide : 2 ≤ 5) a
                  ⟨fun i => R.val (H.val i),R.property.comp H.property⟩
                  ⟨fun i => V.val (H.val i),V.property.comp H.property⟩)+
              (s : ℝ)^3*∑ H : OrderedTuple 3 s, permAnalyticInfluenceLayer (by decide : 3 ≤ 5) a
                ⟨fun i => R.val (H.val i),R.property.comp H.property⟩
                ⟨fun i => V.val (H.val i),V.property.comp H.property⟩) := by
  classical
  let m := n-s
  let N : ℝ := Fintype.card (Equiv.Perm (Fin m))
  let E : ℝ := (∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π^2)/
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
  have hN : 0 < N := by dsimp only [N]; positivity
  have hbalance : n ≤ 2*(n-s) := by omega
  obtain ⟨b,hrep⟩ := exists_isLayeredNormalizedRepresentation 5
    (coefficientRepresentation (coefficientAvoidance a R V))
    (coefficientRepresentation_mem_permDegreeLE _)
  have hb2 := coefficientAvoidance_layer_le (j := 2) (r := 3) (by decide)
    (by omega : 2*(2+3) ≤ n-s) hbalance a ha R V b hrep
  have hb2' : (∑ π : Equiv.Perm (Fin m), coefficientRepresentation (b 2) π^2)/N ≤
      ((2 : ℝ)^43*(s : ℝ)^6/((n-s : ℕ) : ℝ)^3)*E := by
    exact hb2.trans (by gcongr; norm_num)
  have hb3 := coefficientAvoidance_layer_le (j := 3) (r := 2) (by decide)
    (by omega : 2*(3+2) ≤ n-s) hbalance a ha R V b hrep
  have hb3' : (∑ π : Equiv.Perm (Fin m), coefficientRepresentation (b 3) π^2)/N ≤
      ((2 : ℝ)^54*(s : ℝ)^4/((n-s : ℕ) : ℝ)^2)*E := by
    exact hb3.trans (by gcongr; norm_num)
  have hb4 := coefficientAvoidance_lower_layer_le (by omega : 2*(4+1) ≤ n-s)
    hbalance a ha R V b hrep
  have hb4' : (∑ π : Equiv.Perm (Fin m), coefficientRepresentation (b 4) π^2)/N ≤
      ((2 : ℝ)^65*(s : ℝ)^2/((n-s : ℕ) : ℝ))*E := by
    exact hb4.trans (by gcongr; norm_num)
  have hb5 := coefficientAvoidance_top_layer_le hn a ha R V b hrep
  let C := coefficientPrefixPart (h := 1) (k := 4) a R V
  obtain ⟨c,hcrep⟩ := exists_isLayeredNormalizedRepresentation 4
    (coefficientRepresentation C) (coefficientRepresentation_mem_permDegreeLE _)
  have hc2 := quintic_containing_quadratic_layer_le (by omega : 8 ≤ n-s) hbalance a ha R V c hcrep
  have hc3 := quintic_containing_cubic_layer_le (by omega : 8 ≤ n-s) hbalance a ha R V c hcrep
  obtain ⟨t,Gt,ht,hGt,htrep,ht4⟩ := exists_quintic_containing_quartic_top_le
    (by omega : 16 ≤ n-s) hbalance a ha.coordinateSymmetric R V
  have hdual := layered_representation_pairing_layer_eq (by decide : 4 ≤ 4)
    (coefficientRepresentation C) c hcrep
  have horth := normalized_representation_orthogonal_lower (by decide : 3<4) (c 4) (hcrep.1 4) Gt hGt
  have hpair : (∑ π : Equiv.Perm (Fin m), coefficientRepresentation t π*coefficientRepresentation (c 4) π) =
      ∑ π : Equiv.Perm (Fin m), coefficientRepresentation (c 4) π^2 := by
    change coefficientRepresentation C=coefficientRepresentation t+Gt at htrep
    rw [htrep] at hdual
    simp only [Pi.add_apply,add_mul,sum_add_distrib] at hdual
    rw [horth,add_zero] at hdual
    exact hdual
  have hc4mass : (∑ π : Equiv.Perm (Fin m), coefficientRepresentation (c 4) π^2) ≤
      ∑ π : Equiv.Perm (Fin m), coefficientRepresentation t π^2 := by
    have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (Equiv.Perm (Fin m)))
      (coefficientRepresentation t) (coefficientRepresentation (c 4))
    rw [hpair] at hcs
    let B : ℝ := ∑ π : Equiv.Perm (Fin m), coefficientRepresentation (c 4) π^2
    have hB : 0 ≤ B := by dsimp only [B]; positivity
    change B^2 ≤ _*B at hcs
    change B ≤ _
    by_cases hz : B=0
    · rw [hz]; positivity
    · apply (mul_le_mul_iff_right₀ (lt_of_le_of_ne hB (Ne.symm hz))).mp
      nlinarith only [hcs]
  have hc4 := (div_le_div_of_nonneg_right hc4mass hN.le).trans ht4
  let Q := coefficientPrefixPart (h := 2) (k := 3) a R V
  obtain ⟨q,hqrep⟩ := exists_isLayeredNormalizedRepresentation 3
    (coefficientRepresentation Q) (coefficientRepresentation_mem_permDegreeLE _)
  have hq2 := quintic_two_head_quadratic_layer_le (by omega : 6 ≤ n-s) hbalance a ha R V q hqrep
  obtain ⟨v,Gv,hv,hGv,hvrep,hv3⟩ := exists_quintic_containing_cubic_top_le
    (by omega : 12 ≤ n-s) hbalance a ha.coordinateSymmetric R V
  have hdualQ := layered_representation_pairing_layer_eq (by decide : 3 ≤ 3)
    (coefficientRepresentation Q) q hqrep
  have horthQ := normalized_representation_orthogonal_lower (by decide : 2<3) (q 3) (hqrep.1 3) Gv hGv
  have hpairQ : (∑ π : Equiv.Perm (Fin m), coefficientRepresentation v π*coefficientRepresentation (q 3) π) =
      ∑ π : Equiv.Perm (Fin m), coefficientRepresentation (q 3) π^2 := by
    change coefficientRepresentation Q=coefficientRepresentation v+Gv at hvrep
    rw [hvrep] at hdualQ
    simp only [Pi.add_apply,add_mul,sum_add_distrib] at hdualQ
    rw [horthQ,add_zero] at hdualQ
    exact hdualQ
  have hq3mass : (∑ π : Equiv.Perm (Fin m), coefficientRepresentation (q 3) π^2) ≤
      ∑ π : Equiv.Perm (Fin m), coefficientRepresentation v π^2 := by
    have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (Equiv.Perm (Fin m)))
      (coefficientRepresentation v) (coefficientRepresentation (q 3))
    rw [hpairQ] at hcs
    let B : ℝ := ∑ π : Equiv.Perm (Fin m), coefficientRepresentation (q 3) π^2
    have hB : 0 ≤ B := by dsimp only [B]; positivity
    change B^2 ≤ _*B at hcs
    change B ≤ _
    by_cases hz : B=0
    · rw [hz]; positivity
    · apply (mul_le_mul_iff_right₀ (lt_of_le_of_ne hB (Ne.symm hz))).mp
      nlinarith only [hcs]
  have hq3 := (div_le_div_of_nonneg_right hq3mass hN.le).trans hv3
  obtain ⟨p,Gp,hp,hGp,hprep,hp2⟩ := exists_quintic_containing_quadratic_top_le
    (by omega : 8 ≤ n-s) hbalance a ha.coordinateSymmetric R V
  let L (π : Equiv.Perm (Fin m)) : Fin 10 → ℝ :=
    ![coefficientRepresentation (b 2) π,coefficientRepresentation (b 3) π,
      coefficientRepresentation (b 4) π,coefficientRepresentation (b 5) π,
      coefficientRepresentation (c 2) π,coefficientRepresentation (c 3) π,
      coefficientRepresentation (c 4) π,coefficientRepresentation (q 2) π,
      coefficientRepresentation (q 3) π,coefficientRepresentation p π]
  let U : Equiv.Perm (Fin m) → ℝ := fun π => ∑ i : Fin 10, L π i
  let G : Equiv.Perm (Fin m) → ℝ :=
    (coefficientRepresentation (b 0)+coefficientRepresentation (b 1))+
    (coefficientRepresentation (c 0)+coefficientRepresentation (c 1))+
    (coefficientRepresentation (q 0)+coefficientRepresentation (q 1))+
    (Gp+coefficientRepresentation (coefficientPrefixPart (h := 4) (k := 1) a R V)+
      coefficientRepresentation (coefficientPrefixPart (h := 5) (k := 0) a R V))
  have hmono : permDegreeLE m 0 ≤ permDegreeLE m 1 := by
    apply Submodule.span_mono
    rintro H ⟨i,hi,P,Q,rfl⟩
    exact ⟨i,by omega,P,Q,rfl⟩
  have hG : G∈permDegreeLE m 1 :=
    (permDegreeLE m 1).add_mem
      ((permDegreeLE m 1).add_mem
        ((permDegreeLE m 1).add_mem
          ((permDegreeLE m 1).add_mem
            (hmono (coefficientRepresentation_mem_permDegreeLE (b 0)))
            (coefficientRepresentation_mem_permDegreeLE (b 1)))
          ((permDegreeLE m 1).add_mem
            (hmono (coefficientRepresentation_mem_permDegreeLE (c 0)))
            (coefficientRepresentation_mem_permDegreeLE (c 1))))
        ((permDegreeLE m 1).add_mem
          (hmono (coefficientRepresentation_mem_permDegreeLE (q 0)))
          (coefficientRepresentation_mem_permDegreeLE (q 1))))
      ((permDegreeLE m 1).add_mem
        ((permDegreeLE m 1).add_mem hGp (coefficientRepresentation_mem_permDegreeLE _))
        (hmono (coefficientRepresentation_mem_permDegreeLE _)))
  refine ⟨U,G,hG,?_,?_⟩
  · intro π
    have hzero : coefficientPrefixPart (h := 0) (k := 5) a R V=coefficientAvoidance a R V := by
      funext S T
      simp only [coefficientPrefixPart,Nat.choose_zero_right,Nat.cast_one,one_mul,Fintype.sum_unique]
      have happ (X : Fin 0 → Fin n) (Y : Fin 5 → Fin n) : Fin.append X Y=Y := by
        funext i
        fin_cases i <;> rfl
      rw [happ,happ]
      have hh := rawCoefficient_coefficientAvoidance a R V S.val T.val
      rw [rawCoefficient,dite_eq_left S.property,dite_eq_left T.property] at hh
      exact hh.symm
    have hfull := coefficientRepresentation_prefix_parts a ha.coordinateSymmetric R V π
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at hfull
    change coefficientRepresentation a (prefixExtendPermutation R V π) =
      coefficientRepresentation (coefficientPrefixPart (h := 0) (k := 5) a R V) π+
        (coefficientRepresentation C π+
          (coefficientRepresentation Q π+
            (coefficientRepresentation (coefficientPrefixPart (h := 3) (k := 2) a R V) π+
              (coefficientRepresentation (coefficientPrefixPart (h := 4) (k := 1) a R V) π+
                coefficientRepresentation (coefficientPrefixPart (h := 5) (k := 0) a R V) π)))) at hfull
    rw [hzero] at hfull
    have hav := congrFun hrep.2 π
    have hcpoint := congrFun hcrep.2 π
    have hqpoint := congrFun hqrep.2 π
    have hppoint := congrFun hprep π
    simp only [sum_range_succ,sum_range_zero,Finset.sum_apply,Pi.add_apply,zero_add] at hav hcpoint hqpoint hppoint
    dsimp only [U,L,G,Pi.add_apply]
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,add_zero]
    linarith only [hfull,hav,hcpoint,hqpoint,hppoint]
  · have hsq (π : Equiv.Perm (Fin m)) : U π^2 ≤ 10*∑ i : Fin 10, L π i^2 := by
      have hh := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin 10)) (L π) (fun _ => (1 : ℝ))
      simp only [mul_one,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hh
      norm_num only [Nat.cast_ofNat] at hh
      change (∑ i : Fin 10, L π i)^2 ≤ _
      nlinarith only [hh]
    simp only [L,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ] at hsq
    have hsum := sum_le_sum (fun π (hπ : π ∈ (univ : Finset (Equiv.Perm (Fin m)))) => hsq π)
    simp only [sum_add_distrib,← mul_sum,mul_add] at hsum
    have hdiv := div_le_div_of_nonneg_right hsum hN.le
    simp only [add_div,mul_div_assoc,sum_const_zero,mul_zero,add_zero] at hdiv
    change _/N ≤ _ at hb2' hb3' hb4' hb5 hc2 hc3 hc4 hq2 hq3 hp2 ⊢
    nlinarith only [hdiv,hb2',hb3',hb4',hb5,hc2,hc3,hc4,hq2,hq3,hp2]

end Slice.SymmetricGroup
