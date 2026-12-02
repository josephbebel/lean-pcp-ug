import Slice.SymmetricGroup.Gram.Quintic.TwoHead
import Slice.SymmetricGroup.Gram.Quintic.CubicPart
import Slice.SymmetricGroup.Gram.Quintic.HighPart

/-!
# A degree-five restriction is a quadratic function plus a part of small energy

For a normalized degree-5 coefficient array `a` and a prefix pair `(R, V)` of size `s`,
`exists_quintic_restriction_high_three_part_le` writes the restriction of
`F_a = coefficientRepresentation a` to the fiber `π(R) = V` as a function of degree at most two
plus a part whose mean square is bounded by the energy of `F_a` and the analytic influence layers of
`a` on one- and two-element sub-prefixes of `(R, V)`.
-/

open Finset
open scoped BigOperators
noncomputable section
namespace Slice.SymmetricGroup
open AnalyticContraction

/-- If `n - s ≥ 20` and `s ≤ n - s`, the restriction of `F_a` (for a normalized degree-5 array `a`)
to the fiber `π(R) = V` is `U + G` with `G` of degree at most two and the mean square of `U`
bounded by an explicit combination of the mean square of `F_a` on `S_n`, the singleton analytic
influence layers of `a` and its analytic influence layers on two-element sub-prefixes. `U` is the
sum of six functions: the layers of degree `3` to `5` of the head-free part, the cubic and quartic
layers of the one-head part, and the normalized cubic part of the two-head part
(`exists_quintic_containing_cubic_top_le`). -/
theorem exists_quintic_restriction_high_three_part_le {s n : ℕ}
    (hn : 20 ≤ n-s) (hs : s ≤ n-s)
    (a : CoefficientArray 5 n) (ha : IsNormalizedArray 5 a) (R V : OrderedTuple s n) :
    ∃ U G : Equiv.Perm (Fin (n-s)) → ℝ,
      G∈permDegreeLE (n-s) 2 ∧
        (∀ π, coefficientRepresentation a (prefixExtendPermutation R V π)=U π+G π) ∧
        (∑ π : Equiv.Perm (Fin (n-s)), U π^2)/
          (Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ) ≤
            6*((((2 : ℝ)^54*(s : ℝ)^4)/((n-s : ℕ) : ℝ)^2+
                ((2 : ℝ)^65*(s : ℝ)^2)/((n-s : ℕ) : ℝ)+2^(s+1))*
              ((∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π^2)/
                (Fintype.card (Equiv.Perm (Fin n)) : ℝ))+
              (((2 : ℝ)^46*(s : ℝ)^3)/((n-s : ℕ) : ℝ)+32*(s : ℝ))*
                (∑ i : Fin s, permAnalyticInfluenceLayer (by decide : 1 ≤ 5) a
                  (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i)))+
              8*(s : ℝ)^2*∑ H : OrderedTuple 2 s, permAnalyticInfluenceLayer (by decide : 2 ≤ 5) a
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
  obtain ⟨q,Gq,hq,hGq,hqrep,hq3⟩ := exists_quintic_containing_cubic_top_le
    (by omega : 12 ≤ n-s) hbalance a ha.coordinateSymmetric R V
  let L (π : Equiv.Perm (Fin m)) : Fin 6 → ℝ :=
    ![coefficientRepresentation (b 3) π,coefficientRepresentation (b 4) π,
      coefficientRepresentation (b 5) π,coefficientRepresentation (c 3) π,
      coefficientRepresentation (c 4) π,coefficientRepresentation q π]
  let U : Equiv.Perm (Fin m) → ℝ := fun π => ∑ i : Fin 6, L π i
  let G : Equiv.Perm (Fin m) → ℝ :=
    (coefficientRepresentation (b 0)+coefficientRepresentation (b 1)+coefficientRepresentation (b 2))+
    (coefficientRepresentation (c 0)+coefficientRepresentation (c 1)+coefficientRepresentation (c 2))+
    (Gq+coefficientRepresentation (coefficientPrefixPart (h := 3) (k := 2) a R V)+
      coefficientRepresentation (coefficientPrefixPart (h := 4) (k := 1) a R V)+
      coefficientRepresentation (coefficientPrefixPart (h := 5) (k := 0) a R V))
  have hmono {j : ℕ} (hj : j ≤ 2) : permDegreeLE m j ≤ permDegreeLE m 2 := by
    apply Submodule.span_mono
    rintro H ⟨i,hi,P,Q,rfl⟩
    exact ⟨i,hi.trans hj,P,Q,rfl⟩
  have hG : G∈permDegreeLE m 2 :=
    (permDegreeLE m 2).add_mem
      ((permDegreeLE m 2).add_mem
        ((permDegreeLE m 2).add_mem
          ((permDegreeLE m 2).add_mem
            (hmono (by decide : 0 ≤ 2) (coefficientRepresentation_mem_permDegreeLE (b 0)))
            (hmono (by decide : 1 ≤ 2) (coefficientRepresentation_mem_permDegreeLE (b 1))))
          (coefficientRepresentation_mem_permDegreeLE (b 2)))
        ((permDegreeLE m 2).add_mem
          ((permDegreeLE m 2).add_mem
            (hmono (by decide : 0 ≤ 2) (coefficientRepresentation_mem_permDegreeLE (c 0)))
            (hmono (by decide : 1 ≤ 2) (coefficientRepresentation_mem_permDegreeLE (c 1))))
          (coefficientRepresentation_mem_permDegreeLE (c 2))))
      ((permDegreeLE m 2).add_mem
        ((permDegreeLE m 2).add_mem
          ((permDegreeLE m 2).add_mem hGq (coefficientRepresentation_mem_permDegreeLE _))
          (hmono (by decide : 1 ≤ 2) (coefficientRepresentation_mem_permDegreeLE _)))
        (hmono (by decide : 0 ≤ 2) (coefficientRepresentation_mem_permDegreeLE _)))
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
          (coefficientRepresentation (coefficientPrefixPart (h := 2) (k := 3) a R V) π+
            (coefficientRepresentation (coefficientPrefixPart (h := 3) (k := 2) a R V) π+
              (coefficientRepresentation (coefficientPrefixPart (h := 4) (k := 1) a R V) π+
                coefficientRepresentation (coefficientPrefixPart (h := 5) (k := 0) a R V) π)))) at hfull
    rw [hzero] at hfull
    have hav := congrFun hrep.2 π
    have hcpoint := congrFun hcrep.2 π
    have hqpoint := congrFun hqrep π
    simp only [sum_range_succ,sum_range_zero,Finset.sum_apply,Pi.add_apply,zero_add] at hav hcpoint hqpoint
    dsimp only [U,L,G,Pi.add_apply]
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,add_zero]
    linarith only [hfull,hav,hcpoint,hqpoint]
  · have hsq (π : Equiv.Perm (Fin m)) : U π^2 ≤ 6*∑ i : Fin 6, L π i^2 := by
      have hh := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin 6)) (L π) (fun _ => (1 : ℝ))
      simp only [mul_one,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hh
      norm_num only [Nat.cast_ofNat] at hh
      change (∑ i : Fin 6, L π i)^2 ≤ _
      nlinarith only [hh]
    simp only [L,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ] at hsq
    have hsum := sum_le_sum (fun π (hπ : π ∈ (univ : Finset (Equiv.Perm (Fin m)))) => hsq π)
    simp only [sum_add_distrib,← mul_sum,mul_add] at hsum
    have hdiv := div_le_div_of_nonneg_right hsum hN.le
    simp only [add_div,mul_div_assoc,sum_const_zero,mul_zero,add_zero] at hdiv
    change _/N ≤ _ at hb3' hb4' hb5 hc3 hc4 hq3 ⊢
    nlinarith only [hdiv,hb3',hb4',hb5,hc3,hc4,hq3]

end Slice.SymmetricGroup
