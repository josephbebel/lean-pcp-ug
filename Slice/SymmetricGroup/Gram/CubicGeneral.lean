import Slice.SymmetricGroup.Gram.CubicMeans

/-!
# The cubic layer of a pseudo-random function of arbitrary degree

Let `F` be a function on `S_n` of degree `≤ d` with a layered normalized representation `a`
(Definition 6.1 of Filmus–Kindler–Lifshitz–Minzer, *Hypercontractivity on the symmetric group*),
and suppose `F` is `ε`-pseudo-random (`IsPseudoRandomPerm`: every conditional second moment at
`d` fixed pairs is at most `ε`), with `2^(19d) < n`. This file proves:

* `original_cubic_higher_two_prefix_le`: at two fixed pairs, the conditional second moments of the
  cubic layer and of the sum of all layers of degree `≥ 4` together are at most `2²² ε`;
* `original_cubic_layer_prefix_le`: for `d ≥ 5`, the cubic layer has conditional second moment at
  most `2^(34+3d) ε` at every prefix of `s ≤ d` pairs;
* `permAnalyticInfluence_cubicPlusLayer_le`: if moreover all layers of degree `4, …, d` except one
  degree `k` vanish, every analytic influence `permAnalyticInfluence d a R V` with `2 ≤ s ≤ d` is at
  most `2^(4d²) ε`. This is the analytic-globalness bound of
  `exists_analyticallyGlobal_of_pseudoRandom_large` (Remark 6.7 of the paper) for such `F`.
-/

namespace Slice.SymmetricGroup
open Finset AnalyticContraction
open scoped BigOperators
noncomputable section

/-- For `3 ≤ d`, `2^(19d) < n` and `ε`-pseudo-random `F` of degree `≤ d`, at two fixed pairs
`π(R) = V` the conditional second moment of the cubic layer plus that of the sum of all layers of
degree `≥ 4` is at most `2²² ε`. -/
theorem original_cubic_higher_two_prefix_le {d n : ℕ} (hd : 3 ≤ d) (hn : 2^(19*d) < n)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ j, CoefficientArray j n)
    (hrep : IsLayeredNormalizedRepresentation d F a)
    {ε : ℝ} (hpr : IsPseudoRandomPerm d ε F) (R V : OrderedTuple 2 n) :
    permCondSq (coefficientRepresentation (a 3)) R V+
      permCondSq (fun π => ∑ j ∈ range (d-3), coefficientRepresentation (a (j+4)) π) R V ≤ (2 : ℝ)^22*ε := by
  classical
  have hn3 : 2^57 < n := (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left 19 hd)).trans_lt hn
  have hlarge : 16777218 ≤ n := by norm_num at hn3; omega
  have hfour : 4*d ≤ n-1 := by
    calc
      _ ≤ 4*2^d := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
      _ = 2^(d+2) := by ring
      _ ≤ 2^(19*d) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ n-1 := by omega
  let R0 : OrderedTuple 0 n := ⟨Fin.elim0,by intro i; exact Fin.elim0 i⟩
  let N : ℝ := Fintype.card (Equiv.Perm (Fin n))
  let M : ℝ := Fintype.card (Equiv.Perm (Fin (n-2)))
  let c : ℝ := coefficientRepresentation (a 0) (Equiv.refl (Fin n))
  have hN : 0 < N := by dsimp [N]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hc (π : Equiv.Perm (Fin n)) : coefficientRepresentation (a 0) π=c := by
    simp [c,coefficientRepresentation,permMonomial]
  have hglobal : (∑ π : Equiv.Perm (Fin n), F π^2)/N ≤ ε := by
    simpa [permCondSq,N] using permCondSq_le_of_pseudoRandomPerm (by omega : 0 ≤ d)
      (by omega : d ≤ n) hpr R0 R0
  have hε : 0 ≤ ε := (by positivity : 0 ≤ (∑ π : Equiv.Perm (Fin n), F π^2)/N).trans hglobal
  have hc2 : c^2 ≤ ε := by
    have h := div_le_div_of_nonneg_right (layer_secondMoment_le (by omega : 0 ≤ d) F a hrep) hN.le
    simp only [hc,sum_const,card_univ,nsmul_eq_mul] at h
    change N*c^2/N ≤ _ at h
    rw [mul_div_cancel_left₀ _ hN.ne'] at h
    exact h.trans hglobal
  have hE3 : (∑ π : Equiv.Perm (Fin n), coefficientRepresentation (a 3) π^2)/N ≤ ε :=
    (div_le_div_of_nonneg_right (layer_secondMoment_le (by omega : 3 ≤ d) F a hrep) hN.le).trans hglobal
  have hlin : IsPseudoRandomPerm 1 (18*ε) (coefficientRepresentation (a 1)) := by
    intro P Q
    exact original_layer_singleton_prefix_le (by omega : 1 ≤ d) hfour (by omega : 1 ≤ d)
      le_rfl F a hrep hpr P Q
  have hlinear := permCondSq_linear_amplified (by decide : 1 ≤ 2) (by omega : 2*2 ≤ n)
    (coefficientRepresentation_mem_permDegreeLE (a 1)) hlin R V
  norm_num at hlinear
  have hquad := original_quadratic_two_prefix_le (by omega : 2 ≤ d) hn F a hrep hpr R V
  have hI (P Q : OrderedTuple 1 n) :
      permAnalyticInfluenceLayer (by decide : 1 ≤ 3) (a 3) P Q ≤ 5184*ε := by
    obtain ⟨u,hu,P',Q',hsize,hbound⟩ := exists_coefficient_prefix_energy_le
      (by decide : 1 ≤ 3) (by decide : 1 ≤ 3)
      (by simpa using hn3 : 2^(19*3) < n) (a 3) (hrep.1 3) P Q
    have hsum := sum_le_sum (fun σ (hσ : σ ∈ (univ : Finset (Equiv.Perm (Fin 3)))) =>
      original_layer_singleton_prefix_le (by omega : 1 ≤ d) hfour (by omega : 3 ≤ d)
        (hu σ) F a hrep hpr (P' σ) (Q' σ))
    simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_perm,Fintype.card_fin] at hsum
    norm_num at hsum hbound
    linarith only [hbound,hsum]
  have hIsum : (∑ i : Fin 2, permAnalyticInfluenceLayer (by decide : 1 ≤ 3) (a 3)
      (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i))) ≤ 10368*ε := by
    have h := sum_le_sum (fun i (hi : i ∈ (univ : Finset (Fin 2))) =>
      hI (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i)))
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,show (2 : ℝ)*(5184*ε)=10368*ε by ring] using h
  obtain ⟨U,G,hG,hpoint,hU⟩ := exists_cubic_restriction_high_part_le (by omega : 12 ≤ n-2)
    (by omega : 2 ≤ n-2) (a 3) (hrep.1 3) R V
  have hfrac : 4194304*(2 : ℝ)^2/((n-2 : ℕ) : ℝ) ≤ 1 := by
    apply (div_le_iff₀ (by exact_mod_cast (show 0 < n-2 by omega))).mpr
    norm_num
    exact_mod_cast (show 16777216 ≤ n-2 by omega)
  have hUbound : (∑ π : Equiv.Perm (Fin (n-2)), U π^2)/M ≤ 498819*ε := by
    let E : ℝ := (∑ π : Equiv.Perm (Fin n), coefficientRepresentation (a 3) π^2)/N
    have hE : 0 ≤ E := by dsimp [E]; positivity
    have hfactor : (4194304*(2 : ℝ)^2/((n-2 : ℕ) : ℝ)+384)*E ≤ 385*ε := by
      calc
        _ ≤ (1+384)*E := mul_le_mul_of_nonneg_right (by linarith only [hfrac]) hE
        _ ≤ 385*ε := by change E ≤ ε at hE3; linarith only [hE3]
    change _/M ≤ 3*((4194304*(2 : ℝ)^2/((n-2 : ℕ) : ℝ)+384)*E+8*(2 : ℝ)*_) at hU
    linarith only [hU,hfactor,hIsum]
  let X : Equiv.Perm (Fin (n-2)) → ℝ := fun π => coefficientRepresentation (a 3) (prefixExtendPermutation R V π)
  let Y : Equiv.Perm (Fin (n-2)) → ℝ := fun π =>
    ∑ j ∈ range (d-3), coefficientRepresentation (a (j+4)) (prefixExtendPermutation R V π)
  have horth : (∑ π : Equiv.Perm (Fin (n-2)), G π*Y π)=0 := by
    simp only [Y,mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro j hj
    exact normalized_restriction_pairing_eq_zero (by omega : 2+1<j+4) (a (j+4)) (hrep.1 (j+4)) R V G hG
  have hpair : (∑ π : Equiv.Perm (Fin (n-2)), X π*Y π)=∑ π, U π*Y π := by
    simp only [X,hpoint,add_mul,sum_add_distrib]
    change (∑ π, U π*Y π)+(∑ π, G π*Y π)=_
    rw [horth,add_zero]
  have hyoung : -2*((∑ π : Equiv.Perm (Fin (n-2)), U π^2)/M)-
      (1/2)*((∑ π, Y π^2)/M) ≤ 2*((∑ π, X π*Y π)/M) := by
    have hs := sum_le_sum (fun π (hπ : π ∈ (univ : Finset (Equiv.Perm (Fin (n-2))))) =>
      show -2*U π^2-(1/2)*Y π^2 ≤ 2*(U π*Y π) by nlinarith [sq_nonneg (2*U π+Y π)])
    simp only [sum_sub_distrib,← mul_sum] at hs
    have hd := div_le_div_of_nonneg_right hs hM.le
    rw [hpair]
    convert hd using 1 <;> ring
  have hF (π : Equiv.Perm (Fin n)) : F π=c+coefficientRepresentation (a 1) π+
      coefficientRepresentation (a 2) π+coefficientRepresentation (a 3) π+
        ∑ j ∈ range (d-3), coefficientRepresentation (a (j+4)) π := by
    have h := congrFun hrep.2 π
    simp only [Finset.sum_apply] at h
    rw [show d+1=4+(d-3) by omega,sum_range_add] at h
    simp only [sum_range_succ,sum_range_zero,zero_add,hc] at h
    have heq (j : ℕ) : coefficientRepresentation (a (4+j)) π = coefficientRepresentation (a (j+4)) π := by rw [Nat.add_comm 4 j]
    simp_rw [heq] at h
    exact h
  have hsq (π : Equiv.Perm (Fin (n-2))) : (X π+Y π)^2 ≤
      4*F (prefixExtendPermutation R V π)^2+4*c^2+
        4*coefficientRepresentation (a 1) (prefixExtendPermutation R V π)^2+
          4*coefficientRepresentation (a 2) (prefixExtendPermutation R V π)^2 := by
    let ρ := prefixExtendPermutation R V π
    have h := hF ρ
    have hxy : X π+Y π = F ρ-c-coefficientRepresentation (a 1) ρ-coefficientRepresentation (a 2) ρ := by
      dsimp only [X,Y,ρ]
      linarith only [h]
    rw [hxy]
    nlinarith only [sq_nonneg (F ρ+c),
      sq_nonneg (F ρ+coefficientRepresentation (a 1) ρ),
      sq_nonneg (F ρ+coefficientRepresentation (a 2) ρ),
      sq_nonneg (c-coefficientRepresentation (a 1) ρ),
      sq_nonneg (c-coefficientRepresentation (a 2) ρ),
      sq_nonneg (coefficientRepresentation (a 1) ρ-coefficientRepresentation (a 2) ρ)]
  have hsum := sum_le_sum (fun π (hπ : π ∈ (univ : Finset (Equiv.Perm (Fin (n-2))))) => hsq π)
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at hsum
  have hdiv := div_le_div_of_nonneg_right hsum hM.le
  have hsmall := permCondSq_le_of_pseudoRandomPerm (by omega : 2 ≤ d) (by omega : d ≤ n) hpr R V
  simp only [permCondSq_eq_prefix_complement_mean] at hsmall hlinear hquad ⊢
  have hEY : (∑ π : Equiv.Perm (Fin (n-2)), (X π+Y π)^2)/M ≤ 149512*ε := by
    change _/M ≤ (4*(∑ π, F (prefixExtendPermutation R V π)^2)+4*(M*c^2)+
      4*(∑ π, coefficientRepresentation (a 1) (prefixExtendPermutation R V π)^2)+
      4*(∑ π, coefficientRepresentation (a 2) (prefixExtendPermutation R V π)^2))/M at hdiv
    have hform (x y z : ℝ) : (4*x+4*(M*c^2)+4*y+4*z)/M =
        4*(x/M)+4*c^2+4*(y/M)+4*(z/M) := by field_simp
    rw [hform] at hdiv
    change _/M ≤ _ at hsmall hlinear hquad
    linarith only [hdiv,hsmall,hlinear,hquad,hc2]
  have hidentity : (∑ π : Equiv.Perm (Fin (n-2)), (X π+Y π)^2)/M =
      (∑ π, X π^2)/M+(∑ π, Y π^2)/M+2*((∑ π, X π*Y π)/M) := by
    have hpoint (x y : ℝ) : (x+y)^2=x^2+y^2+2*(x*y) := by ring
    simp only [hpoint,sum_add_distrib,← mul_sum]
    ring
  change (∑ π, X π^2)/M+(∑ π, Y π^2)/M ≤ _
  have hX : 0 ≤ (∑ π : Equiv.Perm (Fin (n-2)), X π^2)/M := by positivity
  norm_num only [show (2 : ℝ)^22=4194304 by norm_num]
  linarith only [hEY,hidentity,hyoung,hUbound,hX,hε]


/-- For `5 ≤ d`, `2^(19d) < n`, `s ≤ d` and `ε`-pseudo-random `F` of degree `≤ d`, the cubic layer
`coefficientRepresentation (a 3)` has conditional second moment at most `2^(34+3d) ε` on every fiber
`π(R) = V` with `s` fixed pairs. -/
theorem original_cubic_layer_prefix_le {d n s : ℕ} (hd : 5 ≤ d)
    (hn : 2^(19*d) < n) (hsd : s ≤ d)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ j, CoefficientArray j n)
    (hrep : IsLayeredNormalizedRepresentation d F a)
    {ε : ℝ} (hpr : IsPseudoRandomPerm d ε F) (R V : OrderedTuple s n) :
    permCondSq (coefficientRepresentation (a 3)) R V ≤ (2 : ℝ)^(34+3*d)*ε := by
  classical
  have hdn : d ≤ n := (Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by norm_num) (by omega : d ≤ 19*d))).trans hn.le
  have hfour : 4*d ≤ n-1 := by
    calc
      _ ≤ 4*2^d := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
      _ = 2^(d+2) := by ring
      _ ≤ 2^(19*d) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ n-1 := by omega
  let R0 : OrderedTuple 0 n := ⟨Fin.elim0,by intro i; exact Fin.elim0 i⟩
  let N : ℝ := Fintype.card (Equiv.Perm (Fin n))
  let E : ℝ := (∑ π : Equiv.Perm (Fin n), coefficientRepresentation (a 3) π^2)/N
  have hN : 0 < N := by dsimp [N]; positivity
  have hglobal : (∑ π : Equiv.Perm (Fin n), F π^2)/N ≤ ε := by
    simpa [permCondSq,N] using permCondSq_le_of_pseudoRandomPerm (Nat.zero_le d) hdn hpr R0 R0
  have hε : 0 ≤ ε := (by positivity : 0 ≤ (∑ π : Equiv.Perm (Fin n), F π^2)/N).trans hglobal
  have hE : E ≤ ε :=
    (div_le_div_of_nonneg_right (layer_secondMoment_le (by omega : 3 ≤ d) F a hrep) hN.le).trans hglobal
  have hEnonneg : 0 ≤ E := by dsimp [E]; positivity
  by_cases hs0 : s=0
  · subst s
    have hpow : (1 : ℝ) ≤ 2^(34+3*d) := one_le_pow₀ (by norm_num)
    have hh := hE.trans (le_mul_of_one_le_left hε hpow)
    simpa [E,N,permCondSq] using hh
  have hs : 1 ≤ s := by omega
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hbd : d ≤ 2^d := Nat.lt_two_pow_self.le
  have h6 : d^6 ≤ 2^(6*d) := by
    convert Nat.pow_le_pow_left hbd 6 using 1
    ring
  have h2 : d^2 ≤ 2^(6*d) :=
    (Nat.pow_le_pow_right (by omega : 1 ≤ d) (by decide : 2 ≤ 6)).trans h6
  have h1 : d ≤ 2^(6*d) := by
    calc
      _ = d^1 := by ring
      _ ≤ d^6 := Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ _ := h6
  have hp : 1 ≤ 2^(6*d) := one_le_pow₀ (by decide)
  have hdim : 7*d^6+4194304*d^2+2*d+20 < n := by
    have hx : 7*d^6+4194304*d^2+2*d+20 ≤ 2^(19*d) := by
      calc
        _ ≤ (7+4194304+2+20)*2^(6*d) := by nlinarith only [h6,h2,h1,hp]
        _ ≤ 2^23*2^(6*d) := Nat.mul_le_mul_right _ (by decide)
        _ = 2^(23+6*d) := by ring
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact hx.trans_lt hn
  have hs6d : s^6 ≤ d^6 := Nat.pow_le_pow_left hsd 6
  have hs2d : s^2 ≤ d^2 := Nat.pow_le_pow_left hsd 2
  have hs5 : s^5 ≤ d^6 := (Nat.pow_le_pow_left hsd 5).trans (Nat.pow_le_pow_right (by omega) (by decide))
  have hs4 : s^4 ≤ d^6 := (Nat.pow_le_pow_left hsd 4).trans (Nat.pow_le_pow_right (by omega) (by decide))
  have hscalar : s^6+3*s^5+3*s^4+3 ≤ n-s := by omega
  have hmfrac : 4194304*s^2 ≤ n-s := by omega
  have hm : 12 ≤ n-s := by omega
  have hbalance : n ≤ 2*(n-s-1) := by omega
  have hraw (S T : Fin 3 → Fin n) : rawCoefficient (a 3) S T^2 ≤ (2 : ℝ)^29*ε := by
    by_cases hS : Function.Injective S <;> by_cases hT : Function.Injective T
    · rw [rawCoefficient,dite_eq_left hS,dite_eq_left hT]
      exact original_cubic_coefficient_sq_le (by omega) hn F a hrep hpr ⟨S,hS⟩ ⟨T,hT⟩
    · simp only [rawCoefficient,dite_eq_left hS,dite_eq_right hT,zero_pow (by decide : 2 ≠ 0)]
      positivity
    · simp only [rawCoefficient,dite_eq_right hS,zero_pow (by decide : 2 ≠ 0)]
      positivity
    · simp only [rawCoefficient,dite_eq_right hS,zero_pow (by decide : 2 ≠ 0)]
      positivity
  have hmean := normalized_cubic_prefix_mean_sq_le hscalar (a 3) (hrep.1 3) R V
    (by positivity : 0 ≤ (2 : ℝ)^29*ε) hraw
  have hI1 (P Q : OrderedTuple 1 n) : permAnalyticInfluenceLayer (by decide : 1 ≤ 3) (a 3) P Q ≤ 5184*ε := by
    obtain ⟨u,hu,P',Q',hsize,hbound⟩ := exists_coefficient_prefix_energy_le
      (by decide : 1 ≤ 3) (by decide : 1 ≤ 3)
      ((Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left 19 (by omega : 3 ≤ d))).trans_lt hn)
      (a 3) (hrep.1 3) P Q
    have hsum := sum_le_sum (fun σ (hσ : σ ∈ (univ : Finset (Equiv.Perm (Fin 3)))) =>
      original_layer_singleton_prefix_le (by omega : 1 ≤ d) hfour (by omega : 3 ≤ d) (hu σ) F a hrep hpr (P' σ) (Q' σ))
    simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_perm,Fintype.card_fin] at hsum
    norm_num at hsum hbound
    linarith only [hbound,hsum]
  have hsmallCubicTwo : IsPseudoRandomPerm 2 ((2 : ℝ)^22*ε) (coefficientRepresentation (a 3)) := by
    intro P Q
    have h := original_cubic_higher_two_prefix_le (by omega) hn F a hrep hpr P Q
    have htail : 0 ≤ permCondSq (fun π => ∑ j ∈ range (d-3), coefficientRepresentation (a (j+4)) π) P Q := by
      unfold permCondSq
      positivity
    linarith only [h,htail]
  have hI2 (P Q : OrderedTuple 2 n) : permAnalyticInfluenceLayer (by decide : 2 ≤ 3) (a 3) P Q ≤
      288*((2 : ℝ)^22*ε) := by
    obtain ⟨u,hu,P',Q',hsize,hbound⟩ := exists_coefficient_prefix_energy_le
      (by decide : 2 ≤ 3) (by decide : 1 ≤ 3)
      ((Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left 19 (by omega : 3 ≤ d))).trans_lt hn)
      (a 3) (hrep.1 3) P Q
    have hsum := sum_le_sum (fun σ (hσ : σ ∈ (univ : Finset (Equiv.Perm (Fin 3)))) =>
      permCondSq_le_of_pseudoRandomPerm (hu σ) (by omega : 2 ≤ n) hsmallCubicTwo (P' σ) (Q' σ))
    simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_perm,Fintype.card_fin] at hsum
    norm_num at hsum hbound ⊢
    linarith only [hbound,hsum]
  have hI1sum : (∑ i : Fin s, permAnalyticInfluenceLayer (by decide : 1 ≤ 3) (a 3)
      (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i))) ≤ (s : ℝ)*(5184*ε) := by
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      sum_le_sum (fun i (hi : i ∈ (univ : Finset (Fin s))) =>
        hI1 (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i)))
  have hI2sum : (∑ P : OrderedTuple 2 s, permAnalyticInfluenceLayer (by decide : 2 ≤ 3) (a 3)
      ⟨fun q => R.val (P.val q),R.property.comp P.property⟩
      ⟨fun q => V.val (P.val q),V.property.comp P.property⟩) ≤ (s : ℝ)^2*(288*((2 : ℝ)^22*ε)) := by
    have h := sum_le_sum (fun P (hP : P ∈ (univ : Finset (OrderedTuple 2 s))) =>
      hI2 ⟨fun q => R.val (P.val q),R.property.comp P.property⟩ ⟨fun q => V.val (P.val q),V.property.comp P.property⟩)
    simp only [sum_const,card_univ,nsmul_eq_mul] at h
    have hc : (Fintype.card (OrderedTuple 2 s) : ℝ) ≤ (s : ℝ)^2 := by
      have hcard := Fintype.card_le_of_injective (fun P : OrderedTuple 2 s => P.val)
        (fun P Q h => Subtype.ext h)
      simpa only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] using
        (Nat.cast_le (α := ℝ)).mpr hcard
    exact h.trans (mul_le_mul_of_nonneg_right hc (by positivity))
  have hfrac : 4194304*(s : ℝ)^2/((n-s : ℕ) : ℝ) ≤ 1 := by
    apply (div_le_iff₀ (by exact_mod_cast (show 0 < n-s by omega))).mpr
    simpa only [one_mul] using (show (4194304 : ℝ)*(s : ℝ)^2 ≤ ((n-s : ℕ) : ℝ) by exact_mod_cast hmfrac)
  have hfull := cubic_restriction_secondMoment_le hm hbalance (a 3) (hrep.1 3) R V
  have hbound : permCondSq (coefficientRepresentation (a 3)) R V ≤
      (2 : ℝ)^34*(s : ℝ)^6*ε := by
    have h2s : (s : ℝ)^2 ≤ (s : ℝ)^6 := pow_le_pow_right₀ hs1 (by decide)
    have h3s : (s : ℝ)^3 ≤ (s : ℝ)^6 := pow_le_pow_right₀ hs1 (by decide)
    have h4s : (s : ℝ)^4 ≤ (s : ℝ)^6 := pow_le_pow_right₀ hs1 (by decide)
    have h0s : (1 : ℝ) ≤ (s : ℝ)^6 := one_le_pow₀ hs1
    have hbase : (32768*(s : ℝ)^2+4194304*(s : ℝ)^2/((n-s : ℕ) : ℝ)+384+9216*(s : ℝ)^3)*E ≤
        (32768*(s : ℝ)^2+1+384+9216*(s : ℝ)^3)*ε :=
      (mul_le_mul_of_nonneg_right (by linarith only [hfrac]) hEnonneg).trans
        (mul_le_mul_of_nonneg_left hE (by positivity))
    have hsum1 := mul_le_mul_of_nonneg_left hI1sum (by positivity : (0 : ℝ) ≤ 8*(s : ℝ))
    have hsum2 := mul_le_mul_of_nonneg_left hI2sum (by positivity : (0 : ℝ) ≤ (s : ℝ)^2/2)
    have hcost : (2 : ℝ)^33*(s : ℝ)^6+
        3*(32768*(s : ℝ)^2+385+9216*(s : ℝ)^3+41472*(s : ℝ)^2+
          144*(2 : ℝ)^22*(s : ℝ)^4) ≤ (2 : ℝ)^34*(s : ℝ)^6 := by
      norm_num
      linarith only [h2s,h3s,h4s,h0s]
    have hcostε := mul_le_mul_of_nonneg_right hcost hε
    have h0ε : ε ≤ (s : ℝ)^6*ε := le_mul_of_one_le_left hε h0s
    change _ ≤ _+3*((32768*(s : ℝ)^2+4194304*(s : ℝ)^2/((n-s : ℕ) : ℝ)+384+9216*(s : ℝ)^3)*E+_+_) at hfull
    norm_num at hmean hsum2 hcostε ⊢
    nlinarith only [hfull,hmean,hbase,hsum1,hsum2,hcostε,h0ε]
  have hsqall : ∀ t : ℕ, 4 ≤ t → t^2 ≤ 2^t := by
    intro t ht
    induction t,ht using Nat.le_induction with
    | base => norm_num
    | succ j hj ih =>
      rw [pow_succ (2 : ℕ) j]
      nlinarith
  have hspow : s^6 ≤ 2^(3*d) := by
    calc
      _ = (s^2)^3 := by ring
      _ ≤ (2^d)^3 := Nat.pow_le_pow_left ((Nat.pow_le_pow_left hsd 2).trans (hsqall d (by omega))) 3
      _ = _ := by ring
  have hspowR : (s : ℝ)^6 ≤ (2 : ℝ)^(3*d) := by exact_mod_cast hspow
  calc
    _ ≤ (2 : ℝ)^34*(s : ℝ)^6*ε := hbound
    _ ≤ (2 : ℝ)^34*((2 : ℝ)^(3*d))*ε := by gcongr
    _ = _ := by ring


/-- Remark 6.7 for functions with one layer above degree three: if `5 ≤ d`, `2^(19d) < n`,
`4 ≤ k ≤ d`, the layers `a j` with `4 ≤ j ≤ d`, `j ≠ k` vanish and `F` is `ε`-pseudo-random, then
`permAnalyticInfluence d a R V ≤ 2^(4d²) ε` for every pair of `s`-tuples with `2 ≤ s ≤ d`. -/
theorem permAnalyticInfluence_cubicPlusLayer_le {d k n s : ℕ}
    (hd : 5 ≤ d) (hn : 2^(19*d) < n) (hk : 4 ≤ k) (hkd : k ≤ d)
    (hs : 2 ≤ s) (hsd : s ≤ d)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ j, CoefficientArray j n)
    (hrep : IsLayeredNormalizedRepresentation d F a)
    (hsupport : ∀ j, 4 ≤ j → j ≤ d → j ≠ k → a j = 0)
    {ε : ℝ} (hpr : IsPseudoRandomPerm d ε F) (R V : OrderedTuple s n) :
    permAnalyticInfluence d a R V ≤ (2 : ℝ)^(4*d^2)*ε := by
  classical
  have hfour : 4*d ≤ n-1 := by
    calc
      _ ≤ 4*2^d := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
      _ = 2^(d+2) := by ring
      _ ≤ 2^(19*d) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ n-1 := by omega
  have hdn : d ≤ n := by omega
  let R0 : OrderedTuple 0 n := ⟨Fin.elim0,by intro i; exact Fin.elim0 i⟩
  let N : ℝ := Fintype.card (Equiv.Perm (Fin n))
  let c : ℝ := coefficientRepresentation (a 0) (Equiv.refl (Fin n))
  let B : ℝ := (2 : ℝ)^(34+4*d)
  have hN : 0 < N := by dsimp [N]; positivity
  have hB : 1 ≤ B := by dsimp [B]; exact one_le_pow₀ (by norm_num)
  have hc (π : Equiv.Perm (Fin n)) : coefficientRepresentation (a 0) π=c := by
    simp [c,coefficientRepresentation,permMonomial]
  have hmean : (∑ π : Equiv.Perm (Fin n), F π^2)/N ≤ ε := by
    simpa [permCondSq,N] using permCondSq_le_of_pseudoRandomPerm (Nat.zero_le d) hdn hpr R0 R0
  have hε : 0 ≤ ε := (by positivity : 0 ≤ (∑ π : Equiv.Perm (Fin n), F π^2)/N).trans hmean
  have hc2 : c^2 ≤ ε := by
    have h := div_le_div_of_nonneg_right (layer_secondMoment_le (Nat.zero_le d) F a hrep) hN.le
    simp only [hc,sum_const,card_univ,nsmul_eq_mul] at h
    change N*c^2/N ≤ _ at h
    rw [mul_div_cancel_left₀ _ hN.ne'] at h
    exact h.trans hmean
  have hbase : ε ≤ B*ε := by nlinarith only [mul_le_mul_of_nonneg_right hB hε]
  have hF (π : Equiv.Perm (Fin n)) :
      F π = c+coefficientRepresentation (a 1) π+coefficientRepresentation (a 2) π+coefficientRepresentation (a 3) π+
        coefficientRepresentation (a k) π := by
    have h := congrFun hrep.2 π
    simp only [Finset.sum_apply] at h
    rw [h]
    have hterm (j : ℕ) (hj : j ∈ range (d+1)) :
        coefficientRepresentation (a j) π = (if j=0 then c else 0)+
          (if j=1 then coefficientRepresentation (a 1) π else 0)+
          (if j=2 then coefficientRepresentation (a 2) π else 0)+
          (if j=3 then coefficientRepresentation (a 3) π else 0)+
          (if j=k then coefficientRepresentation (a k) π else 0) := by
      by_cases hj0 : j=0
      · subst j
        simp [hc,show (0 : ℕ) ≠ k by omega]
      · by_cases hj1 : j=1
        · subst j
          simp [show (1 : ℕ) ≠ k by omega]
        · by_cases hj2 : j=2
          · subst j
            simp [show (2 : ℕ) ≠ k by omega]
          · by_cases hj3 : j=3
            · subst j
              simp [show (3 : ℕ) ≠ k by omega]
            · by_cases hjk : j=k
              · subst j
                simp [show k ≠ 0 by omega,show k ≠ 1 by omega,show k ≠ 2 by omega,show k ≠ 3 by omega]
              · rw [hsupport j (by omega) (by have := mem_range.mp hj; omega) hjk]
                simp [coefficientRepresentation_zero,hj0,hj1,hj2,hj3,hjk]
    rw [sum_congr rfl hterm,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib]
    simp [hkd,show 1 < d+1 by omega,show 2 < d+1 by omega,show 3 < d+1 by omega]
  have hlinear (u : ℕ) (hu : u ≤ d) (P Q : OrderedTuple u n) :
      permCondSq (coefficientRepresentation (a 1)) P Q ≤ B*ε := by
    have h := original_linear_layer_prefix_le (by omega : 1 ≤ d) hfour hu F a hrep hpr P Q
    have hp : (2 : ℝ)^(7+4*d) ≤ B := by
      dsimp [B]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    exact h.trans (mul_le_mul_of_nonneg_right hp hε)
  have hquadratic (u : ℕ) (hu : u ≤ d) (P Q : OrderedTuple u n) :
      permCondSq (coefficientRepresentation (a 2)) P Q ≤ B*ε := by
    have h := original_quadratic_layer_prefix_le (by omega : 4 ≤ d) hn hu F a hrep hpr P Q
    have hp : (2 : ℝ)^(19+4*d) ≤ B := pow_le_pow_right₀ (by norm_num) (by omega)
    exact h.trans (mul_le_mul_of_nonneg_right hp hε)
  have hcubic (u : ℕ) (hu : u ≤ d) (P Q : OrderedTuple u n) :
      permCondSq (coefficientRepresentation (a 3)) P Q ≤ B*ε := by
    have h := original_cubic_layer_prefix_le hd hn hu F a hrep hpr P Q
    have hp : (2 : ℝ)^(34+3*d) ≤ B := pow_le_pow_right₀ (by norm_num) (by omega)
    exact h.trans (mul_le_mul_of_nonneg_right hp hε)
  have henergy (u : ℕ) (hu : u ≤ d) (P Q : OrderedTuple u n) :
      permCondSq (coefficientRepresentation (a k)) P Q ≤ (2 : ℝ)^(39+4*d)*ε := by
    have hsmall := permCondSq_le_of_pseudoRandomPerm hu hdn hpr P Q
    have h1 := hlinear u hu P Q
    have h2 := hquadratic u hu P Q
    have h3 := hcubic u hu P Q
    rw [permCondSq_eq_prefix_complement_mean] at hsmall h1 h2 h3 ⊢
    let M : ℝ := Fintype.card (Equiv.Perm (Fin (n-u)))
    have hM : 0 < M := by dsimp [M]; positivity
    have hpoint (ρ : Equiv.Perm (Fin (n-u))) :
        coefficientRepresentation (a k) (prefixExtendPermutation P Q ρ)^2 ≤
          5*F (prefixExtendPermutation P Q ρ)^2+5*c^2+
            5*coefficientRepresentation (a 1) (prefixExtendPermutation P Q ρ)^2+
              5*coefficientRepresentation (a 2) (prefixExtendPermutation P Q ρ)^2+
                5*coefficientRepresentation (a 3) (prefixExtendPermutation P Q ρ)^2 := by
      let π := prefixExtendPermutation P Q ρ
      have heq : coefficientRepresentation (a k) π = F π-c-coefficientRepresentation (a 1) π-
          coefficientRepresentation (a 2) π-coefficientRepresentation (a 3) π := by linarith only [hF π]
      change coefficientRepresentation (a k) π^2 ≤ _
      rw [heq]
      have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin 5)))
        (f := ![F π,-c,-coefficientRepresentation (a 1) π,-coefficientRepresentation (a 2) π,-coefficientRepresentation (a 3) π])
      norm_num [Fin.sum_univ_succ] at hcs
      nlinarith only [hcs]
    have hsum := sum_le_sum (fun ρ (hρ : ρ ∈ (univ : Finset (Equiv.Perm (Fin (n-u))))) => hpoint ρ)
    simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at hsum
    have hdiv := div_le_div_of_nonneg_right hsum hM.le
    change _/M ≤ (5*(∑ ρ, F (prefixExtendPermutation P Q ρ)^2)+5*(M*c^2)+
      5*(∑ ρ, coefficientRepresentation (a 1) (prefixExtendPermutation P Q ρ)^2)+
        5*(∑ ρ, coefficientRepresentation (a 2) (prefixExtendPermutation P Q ρ)^2)+
          5*(∑ ρ, coefficientRepresentation (a 3) (prefixExtendPermutation P Q ρ)^2))/M at hdiv
    have hform (x y z w : ℝ) : (5*x+5*(M*c^2)+5*y+5*z+5*w)/M =
        5*(x/M)+5*c^2+5*(y/M)+5*(z/M)+5*(w/M) := by field_simp
    rw [hform] at hdiv
    change _/M ≤ _ at h1 h2 h3 hsmall ⊢
    have hp : (2 : ℝ)^(39+4*d) = 32*B := by dsimp [B]; ring
    rw [hp]
    have hBε : 0 ≤ B*ε := by positivity
    linarith only [hdiv,h1,h2,h3,hsmall,hc2,hbase,hBε]
  have hall (j : ℕ) (hj : 2 ≤ j) (hjd : j ≤ d) (u : ℕ) (hu : u ≤ d) (P Q : OrderedTuple u n) :
      permCondSq (coefficientRepresentation (a j)) P Q ≤ (2 : ℝ)^(39+4*d)*ε := by
    by_cases hj2 : j=2
    · subst j
      have h := hquadratic u hu P Q
      have hp : B ≤ (2 : ℝ)^(39+4*d) := pow_le_pow_right₀ (by norm_num) (by omega)
      exact h.trans (mul_le_mul_of_nonneg_right hp hε)
    · by_cases hj3 : j=3
      · subst j
        have h := hcubic u hu P Q
        have hp : B ≤ (2 : ℝ)^(39+4*d) := pow_le_pow_right₀ (by norm_num) (by omega)
        exact h.trans (mul_le_mul_of_nonneg_right hp hε)
      · by_cases hjk : j=k
        · subst j
          exact henergy u hu P Q
        · rw [hsupport j (by omega) hjd hjk,coefficientRepresentation_zero]
          simp only [permCondSq,Pi.zero_apply,zero_pow (by decide : 2 ≠ 0),sum_const_zero,zero_div]
          positivity
  have hfacall : ∀ j : ℕ, j.factorial^2 ≤ 2^(j^2) := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [Nat.factorial_succ,mul_pow]
      calc
        _ ≤ (2^j)^2*2^(j^2) := Nat.mul_le_mul (Nat.pow_le_pow_left Nat.lt_two_pow_self 2) ih
        _ = 2^(2*j+j^2) := by ring
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hscalar : (8 : ℝ)*(d+1)*(Nat.factorial d : ℝ)^2*(2 : ℝ)^(39+4*d) ≤ (2 : ℝ)^(4*d^2) := by
    have hnat : 8*(d+1)*d.factorial^2*2^(39+4*d) ≤ 2^(4*d^2) := by
      calc
        _ ≤ 8*2^d*2^(d^2)*2^(39+4*d) := Nat.mul_le_mul_right _
          (Nat.mul_le_mul (Nat.mul_le_mul_left _ Nat.lt_two_pow_self) (hfacall d))
        _ = 2^(42+5*d+d^2) := by ring
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by nlinarith [Nat.mul_le_mul_left d hd])
    exact_mod_cast hnat
  have hterm (j : ℕ) (hj : j ∈ range (d+1)) :
      (if h : s ≤ j then permAnalyticInfluenceLayer h (a j) R V else 0) ≤
        8*(Nat.factorial d : ℝ)^2*(2 : ℝ)^(39+4*d)*ε := by
    have hjd : j ≤ d := by have := mem_range.mp hj; omega
    by_cases hsj : s ≤ j
    · rw [dite_eq_left hsj]
      have hnj : 2^(19*j) < n :=
        (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left 19 hjd)).trans_lt hn
      obtain ⟨u,hu,P,Q,hsize,hbound⟩ := exists_coefficient_prefix_energy_le hsj (by omega : 1 ≤ j)
        hnj (a j) (hrep.1 j) R V
      have hsum : (∑ σ : Equiv.Perm (Fin j), permCondSq (coefficientRepresentation (a j)) (P σ) (Q σ)) ≤
          (Nat.factorial j : ℝ)*((2 : ℝ)^(39+4*d)*ε) := by
        have h := sum_le_sum (fun σ (hσ : σ ∈ (univ : Finset (Equiv.Perm (Fin j)))) =>
          hall j (by omega) hjd (u σ) ((hu σ).trans hsd) (P σ) (Q σ))
        simpa only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_perm,Fintype.card_fin] using h
      have hfac : (Nat.factorial j : ℝ) ≤ Nat.factorial d := by exact_mod_cast Nat.factorial_le hjd
      calc
        _ ≤ 8*(Nat.factorial j : ℝ)*∑ σ : Equiv.Perm (Fin j),
            permCondSq (coefficientRepresentation (a j)) (P σ) (Q σ) := hbound
        _ ≤ 8*(Nat.factorial j : ℝ)*((Nat.factorial j : ℝ)*((2 : ℝ)^(39+4*d)*ε)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = 8*(Nat.factorial j : ℝ)^2*(2 : ℝ)^(39+4*d)*ε := by ring
        _ ≤ _ := by gcongr
    · rw [dite_eq_right hsj]
      positivity
  unfold permAnalyticInfluence
  calc
    _ ≤ ∑ j ∈ range (d+1), 8*(Nat.factorial d : ℝ)^2*(2 : ℝ)^(39+4*d)*ε := sum_le_sum hterm
    _ = (8 : ℝ)*(d+1)*(Nat.factorial d : ℝ)^2*(2 : ℝ)^(39+4*d)*ε := by
      simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hscalar hε

end
end Slice.SymmetricGroup
