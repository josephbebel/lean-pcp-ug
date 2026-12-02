import Slice.SymmetricGroup.Gram.Quartic.Linear
import Slice.SymmetricGroup.Gram.Quartic.HighTwo
import Slice.SymmetricGroup.Gram.OuterBand

/-!
# A degree-four restriction is a constant plus a part of small energy

For a normalized degree-4 coefficient array `a` and a prefix pair `(R, V)` of size `s ≤ 5`,
`exists_quartic_restriction_high_one_part_le` writes the restriction
`π ↦ F_a (prefixExtendPermutation R V π)` of `F_a = coefficientRepresentation a` as a constant plus
a function whose mean square is bounded by the energy of `F_a` and the analytic influence layers of
`a` on sub-prefixes of `(R, V)`.
-/

namespace Slice.SymmetricGroup
open Finset AnalyticContraction
open scoped BigOperators
noncomputable section

/-- If `s ≤ 5`, `n - s ≥ 10^6` and `n ≤ 2(n - s)`, the restriction of `F_a` (for a normalized
degree-4 array `a`) to the fiber `π(R) = V` is `U + G` with `G` constant and the mean square of `U`
bounded by an explicit combination of the mean square of `F_a` on `S_n` and the analytic influence
layers of `a` on sub-prefixes of `(R, V)` of size at most three. `U` consists of the layers of
degree `1` to `4` of the restriction's layered normalized representation: the linear layer is
bounded by `quartic_restriction_linear_layer_le` and the others by
`exists_quartic_restriction_high_two_part_le`. -/
theorem exists_quartic_restriction_high_one_part_le {s n : ℕ}
    (hs : s ≤ 5) (hn : 1000000 ≤ n-s) (hbalance : n ≤ 2*(n-s))
    (a : CoefficientArray 4 n) (ha : IsNormalizedArray 4 a) (R V : OrderedTuple s n) :
    ∃ U G : Equiv.Perm (Fin (n-s)) → ℝ,
      G∈permDegreeLE (n-s) 0 ∧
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
                ⟨fun q => V.val (P.val q),V.property.comp P.property⟩)+
            4*((∑ H : OrderedTuple 0 s, permAnalyticInfluenceLayer (by decide : 0 ≤ 4) a
                ⟨fun i => R.val (H.val i),R.property.comp H.property⟩
                ⟨fun i => V.val (H.val i),V.property.comp H.property⟩)+
              (∑ H : OrderedTuple 1 s, permAnalyticInfluenceLayer (by decide : 1 ≤ 4) a
                ⟨fun i => R.val (H.val i),R.property.comp H.property⟩
                ⟨fun i => V.val (H.val i),V.property.comp H.property⟩)+
              (∑ H : OrderedTuple 2 s, permAnalyticInfluenceLayer (by decide : 2 ≤ 4) a
                ⟨fun i => R.val (H.val i),R.property.comp H.property⟩
                ⟨fun i => V.val (H.val i),V.property.comp H.property⟩)+
              ((s : ℝ)^3/4)*(∑ H : OrderedTuple 3 s, permAnalyticInfluenceLayer (by decide : 3 ≤ 4) a
                ⟨fun i => R.val (H.val i),R.property.comp H.property⟩
                ⟨fun i => V.val (H.val i),V.property.comp H.property⟩)) := by
  classical
  let m := n-s
  let N : ℝ := Fintype.card (Equiv.Perm (Fin m))
  let F : Equiv.Perm (Fin m) → ℝ := fun π => coefficientRepresentation a (prefixExtendPermutation R V π)
  have hN : 0 < N := by dsimp [N]; positivity
  obtain ⟨T,hT,hpointT⟩ := exists_restriction_avoiding_remainder a R V
  have hdeg : F∈permDegreeLE m 4 := by
    have hmono : permDegreeLE m 3 ≤ permDegreeLE m 4 := by
      apply Submodule.span_mono
      rintro f ⟨j,hj,P,Q,rfl⟩
      exact ⟨j,by omega,P,Q,rfl⟩
    have heq : F=coefficientRepresentation (coefficientAvoidance a R V)+T := by
      funext π
      exact hpointT π
    rw [heq]
    exact (permDegreeLE m 4).add_mem (coefficientRepresentation_mem_permDegreeLE _) (hmono hT)
  obtain ⟨b,hrep⟩ := exists_isLayeredNormalizedRepresentation 4 F hdeg
  have hlin := quartic_restriction_linear_layer_le hs hn hbalance a ha R V b hrep
  obtain ⟨U0,G0,hG0,hpoint0,hU0⟩ := exists_quartic_restriction_high_two_part_le
    (by omega : 16 ≤ n-s) (by omega : s ≤ n-s) a ha R V
  let H : Equiv.Perm (Fin m) → ℝ :=
    coefficientRepresentation (b 2)+coefficientRepresentation (b 3)+coefficientRepresentation (b 4)
  let G : Equiv.Perm (Fin m) → ℝ := coefficientRepresentation (b 0)
  let U : Equiv.Perm (Fin m) → ℝ := coefficientRepresentation (b 1)+H
  have hF (π : Equiv.Perm (Fin m)) : F π=G π+coefficientRepresentation (b 1) π+H π := by
    have hh := congrFun hrep.2 π
    simp only [sum_range_succ,sum_range_zero,Finset.sum_apply,zero_add] at hh
    dsimp only [G,H,Pi.add_apply]
    linarith only [hh]
  have h23 := coefficientRepresentation_mixed_degree_sum_eq_zero (by decide : 2<3) (b 2) (b 3) (hrep.1 3)
  have h24 := coefficientRepresentation_mixed_degree_sum_eq_zero (by decide : 2<4) (b 2) (b 4) (hrep.1 4)
  have h34 := coefficientRepresentation_mixed_degree_sum_eq_zero (by decide : 3<4) (b 3) (b 4) (hrep.1 4)
  have hHmass : (∑ π : Equiv.Perm (Fin m), H π^2) =
      (∑ π, coefficientRepresentation (b 2) π^2)+(∑ π, coefficientRepresentation (b 3) π^2)+
        (∑ π, coefficientRepresentation (b 4) π^2) := by
    have hsquare (x y z : ℝ) : (x+y+z)^2=x^2+y^2+z^2+2*(x*y)+2*(x*z)+2*(y*z) := by ring
    simp only [H,Pi.add_apply,hsquare,sum_add_distrib,← mul_sum,h23,h24,h34]
    ring
  have hFH : (∑ π : Equiv.Perm (Fin m), F π*H π)=∑ π : Equiv.Perm (Fin m), H π^2 := by
    simp only [H,Pi.add_apply,mul_add,sum_add_distrib]
    rw [layered_representation_pairing_layer_eq (by decide : 2 ≤ 4) F b hrep,
      layered_representation_pairing_layer_eq (by decide : 3 ≤ 4) F b hrep,
      layered_representation_pairing_layer_eq (by decide : 4 ≤ 4) F b hrep]
    exact hHmass.symm
  have hG0H : (∑ π : Equiv.Perm (Fin m), G0 π*H π)=0 := by
    simp only [H,Pi.add_apply,mul_add,sum_add_distrib]
    rw [normalized_representation_orthogonal_lower (by decide : 1<2) (b 2) (hrep.1 2) G0 hG0,
      normalized_representation_orthogonal_lower (by decide : 1<3) (b 3) (hrep.1 3) G0 hG0,
      normalized_representation_orthogonal_lower (by decide : 1<4) (b 4) (hrep.1 4) G0 hG0]
    ring
  have hU0H : (∑ π : Equiv.Perm (Fin m), U0 π*H π)=∑ π : Equiv.Perm (Fin m), H π^2 := by
    change (∑ π : Equiv.Perm (Fin m), coefficientRepresentation a (prefixExtendPermutation R V π)*H π)=_ at hFH
    simp_rw [hpoint0,add_mul] at hFH
    rw [sum_add_distrib,hG0H,add_zero] at hFH
    exact hFH
  have hHle : (∑ π : Equiv.Perm (Fin m), H π^2) ≤ ∑ π, U0 π^2 := by
    have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (Equiv.Perm (Fin m))) U0 H
    rw [hU0H] at hcs
    let M : ℝ := ∑ π : Equiv.Perm (Fin m), H π^2
    have hM : 0 ≤ M := by dsimp [M]; positivity
    change M^2 ≤ _*M at hcs
    change M ≤ _
    by_cases hz : M=0
    · rw [hz]; positivity
    · apply (mul_le_mul_iff_right₀ (lt_of_le_of_ne hM (Ne.symm hz))).mp
      nlinarith only [hcs]
  have h1H : (∑ π : Equiv.Perm (Fin m), coefficientRepresentation (b 1) π*H π)=0 := by
    simp only [H,Pi.add_apply,mul_add,sum_add_distrib]
    rw [coefficientRepresentation_mixed_degree_sum_eq_zero (by decide : 1<2) (b 1) (b 2) (hrep.1 2),
      coefficientRepresentation_mixed_degree_sum_eq_zero (by decide : 1<3) (b 1) (b 3) (hrep.1 3),
      coefficientRepresentation_mixed_degree_sum_eq_zero (by decide : 1<4) (b 1) (b 4) (hrep.1 4)]
    ring
  have henergy : (∑ π : Equiv.Perm (Fin m), U π^2) =
      (∑ π, coefficientRepresentation (b 1) π^2)+(∑ π, H π^2) := by
    have hsquare (x y : ℝ) : (x+y)^2=x^2+y^2+2*(x*y) := by ring
    simp only [U,Pi.add_apply,hsquare,sum_add_distrib,← mul_sum,h1H]
    ring
  refine ⟨U,G,coefficientRepresentation_mem_permDegreeLE _,?_,?_⟩
  · intro π
    change F π=_
    rw [hF]
    dsimp only [U,Pi.add_apply]
    ring
  · have hh := div_le_div_of_nonneg_right hHle hN.le
    rw [henergy,add_div]
    change _/N ≤ _ at hlin hU0
    nlinarith only [hh,hlin,hU0]

end
end Slice.SymmetricGroup
