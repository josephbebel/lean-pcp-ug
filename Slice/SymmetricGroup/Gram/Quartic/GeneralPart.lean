import Slice.SymmetricGroup.Gram.Quartic.GeneralLinear
import Slice.SymmetricGroup.Gram.Quartic.HighOne

/-!
# Degree-four restrictions to a prefix of arbitrary size

For a normalized degree-4 coefficient array `a` and a pair of ordered `s`-tuples `(R, V)`, the
restriction of `F_a = coefficientRepresentation a` to the fiber `π(R) = V` is the function
`π ↦ F_a (prefixExtendPermutation R V π)` on `S_{n-s}`. This file proves, for every `s` (with
`n - s` large in terms of `s`), a bound on the squared mean of this restriction in terms of the
largest squared coefficient (`normalized_quartic_prefix_mean_general_sq_le`), and its
decomposition into a constant plus a part bounded by the energy of `F_a` and the analytic
influences of `a` (`exists_quartic_restriction_high_one_part_general_le`). These extend
`normalized_quartic_prefix_mean_sq_le` and `exists_quartic_restriction_high_one_part_le`, which
assume `s ≤ 5`.
-/

namespace Slice.SymmetricGroup
open Finset AnalyticContraction
open scoped BigOperators
noncomputable section

/-- For `h + k = 4`, `k ≥ 1` and `m ≥ 6(s+1)^8 + 4`,
`(C(h+k, h) / m^{(k)})² · s^(2h+4k) ≤ 1`, where `m^{(k)} = m.descFactorial k`. This is the factor
with which a fixed-head part of the restriction with a tail of length `k ≥ 1` enters its mean. -/
theorem quartic_scalar_factor_general_le {h k s m : ℕ} (hd : h+k=4) (hk : 1 ≤ k)
    (hm : 6*(s+1)^8+4 ≤ m) :
    (((h+k).choose h : ℝ)/(m.descFactorial k : ℝ))^2*(s : ℝ)^(2*h+4*k) ≤ 1 := by
  have hh : h ≤ 4 := by omega
  have hk4 : k ≤ 4 := by omega
  have hchoose : (h+k).choose h ≤ 6 := by
    rw [hd]
    interval_cases h <;> decide
  have hpow : s^(h+2*k) ≤ (s+1)^8 :=
    (Nat.pow_le_pow_left (Nat.le_succ s) _).trans
      (Nat.pow_le_pow_right (by omega : 1 ≤ s+1) (by omega))
  have hnat : (h+k).choose h*s^(h+2*k) ≤ m.descFactorial k := by
    calc
      _ ≤ 6*(s+1)^8 := Nat.mul_le_mul hchoose hpow
      _ ≤ m+1-k := by omega
      _ ≤ (m+1-k)^k := le_self_pow (by omega : 1 ≤ m+1-k) (by omega : k ≠ 0)
      _ ≤ _ := Nat.pow_sub_le_descFactorial m k
  have hD : 0 < (m.descFactorial k : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (show k ≤ m by omega)
  have hC : ((h+k).choose h : ℝ)*(s : ℝ)^(h+2*k) ≤ (m.descFactorial k : ℝ) := by
    exact_mod_cast hnat
  have hratio : ((h+k).choose h : ℝ)*(s : ℝ)^(h+2*k)/(m.descFactorial k : ℝ) ≤ 1 :=
    (div_le_one hD).mpr hC
  have hnonneg : 0 ≤ ((h+k).choose h : ℝ)*(s : ℝ)^(h+2*k)/(m.descFactorial k : ℝ) := by positivity
  have heq : (((h+k).choose h : ℝ)/(m.descFactorial k : ℝ))^2*(s : ℝ)^(2*h+4*k) =
      (((h+k).choose h : ℝ)*(s : ℝ)^(h+2*k)/(m.descFactorial k : ℝ))^2 := by
    rw [show 2*h+4*k=(h+2*k)*2 by omega,pow_mul]
    ring
  rw [heq]
  nlinarith only [hratio,hnonneg]

/-- If every squared coefficient of the normalized degree-4 array `a` is at most `η` and
`n - s ≥ 6(s+1)^8 + 4`, then the squared mean over `S_{n-s}` of the restriction of `F_a` to the
fiber `π(R) = V` is at most `5(s^8 + 4) η`. The restriction is the sum of the five fixed-head parts
`coefficientPrefixPart` with `h = 0, …, 4` heads; the four with a nonempty tail have squared mean at
most `η` by `quartic_scalar_factor_general_le`, and the part with four heads at most `s^8 η`. -/
theorem normalized_quartic_prefix_mean_general_sq_le {s n : ℕ} (hn : 6*(s+1)^8+4 ≤ n-s)
    (a : CoefficientArray 4 n) (ha : IsNormalizedArray 4 a)
    (R V : OrderedTuple s n) {η : ℝ} (hη : 0 ≤ η)
    (hcoef : ∀ S T : Fin 4 → Fin n, rawCoefficient a S T^2 ≤ η) :
    ((∑ π : Equiv.Perm (Fin (n-s)), coefficientRepresentation a (prefixExtendPermutation R V π)) /
      (Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ))^2 ≤ 5*((s : ℝ)^8+4)*η := by
  classical
  let M : ℝ := Fintype.card (Equiv.Perm (Fin (n-s)))
  let μ (h k : ℕ) (b : CoefficientArray (h+k) n) : ℝ :=
    (∑ π : Equiv.Perm (Fin (n-s)),
      coefficientRepresentation (coefficientPrefixPart (h := h) (k := k) b R V) π)/M
  have hpart {h k : ℕ} (hd : h+k=4) (hk : 1 ≤ k)
      (b : CoefficientArray (h+k) n) (hb : IsNormalizedArray (h+k) b)
      (hbc : ∀ S T, rawCoefficient b S T^2 ≤ η) : μ h k b^2 ≤ η := by
    have hbnd := normalized_prefixPart_mean_sq_le (by omega : k ≤ n-s) (h := h) (k := k) b hb R V hbc
    have hf := quartic_scalar_factor_general_le hd hk hn
    change μ h k b^2 ≤ _ at hbnd
    calc
      _ ≤ _ := hbnd
      _ = ((((h+k).choose h : ℝ)/((n-s).descFactorial k : ℝ))^2*(s : ℝ)^(2*h+4*k))*η := by ring
      _ ≤ 1*η := mul_le_mul_of_nonneg_right hf hη
      _ = _ := one_mul η
  have h0 : μ 0 4 a^2 ≤ η := hpart (h := 0) (k := 4) rfl (by decide) a ha hcoef
  have h1 : μ 1 3 a^2 ≤ η := hpart (h := 1) (k := 3) rfl (by decide) a ha hcoef
  have h2 : μ 2 2 a^2 ≤ η := hpart (h := 2) (k := 2) rfl (by decide) a ha hcoef
  have h3 : μ 3 1 a^2 ≤ η := hpart (h := 3) (k := 1) rfl (by decide) a ha hcoef
  have h4 : μ 4 0 a^2 ≤ (s : ℝ)^8*η := by
    have h := normalized_prefixPart_mean_sq_le (by omega : 0 ≤ n-s) (h := 4) (k := 0) a ha R V hcoef
    simpa only [Nat.descFactorial_zero,Nat.choose_self,Nat.cast_one,div_one,one_pow,
      one_mul,show 2*4+4*0=8 by decide,μ,M] using h
  have hfull : (∑ π : Equiv.Perm (Fin (n-s)), coefficientRepresentation a (prefixExtendPermutation R V π))/M =
      μ 0 4 a+μ 1 3 a+μ 2 2 a+μ 3 1 a+μ 4 0 a := by
    simp_rw [quartic_prefix_restriction_eq a ha.coordinateSymmetric R V,
      ← quartic_zero_head_eq_avoidance a R V]
    simp only [sum_add_distrib,add_div,μ]
  change (_/M)^2 ≤ _
  rw [hfull]
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin 5)))
    (f := ![μ 0 4 a,μ 1 3 a,μ 2 2 a,μ 3 1 a,μ 4 0 a])
  norm_num [Fin.sum_univ_succ] at hcs
  nlinarith only [hcs,h0,h1,h2,h3,h4]


/-- If `n - s ≥ 10^6` and `n ≤ 2(n - s)`, the restriction of `F_a` (for a normalized degree-4
array `a`) to the fiber `π(R) = V` is `U + G` with `G` constant and the mean square of `U` bounded
by an explicit combination of the mean square of `F_a` on `S_n` and the analytic influence layers
of `a` on sub-prefixes of `(R, V)` of size at most three. `U` consists of the layers of degree
`1` to `4` of the restriction's layered normalized representation: the linear layer is bounded by
`quartic_restriction_linear_layer_general_le` and the others by
`exists_quartic_restriction_high_two_part_le`. -/
theorem exists_quartic_restriction_high_one_part_general_le {s n : ℕ}
    (hn : 1000000 ≤ n-s) (hbalance : n ≤ 2*(n-s))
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
            4*((s : ℝ)^6*(∑ H : OrderedTuple 0 s, permAnalyticInfluenceLayer (by decide : 0 ≤ 4) a
                ⟨fun i => R.val (H.val i),R.property.comp H.property⟩
                ⟨fun i => V.val (H.val i),V.property.comp H.property⟩)+
              (s : ℝ)^5*(∑ H : OrderedTuple 1 s, permAnalyticInfluenceLayer (by decide : 1 ≤ 4) a
                ⟨fun i => R.val (H.val i),R.property.comp H.property⟩
                ⟨fun i => V.val (H.val i),V.property.comp H.property⟩)+
              (s : ℝ)^4*(∑ H : OrderedTuple 2 s, permAnalyticInfluenceLayer (by decide : 2 ≤ 4) a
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
  have hlin := quartic_restriction_linear_layer_general_le hn hbalance a ha R V b hrep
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
