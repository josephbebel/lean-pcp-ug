import Slice.SymmetricGroup.Gram.Quintic.HighThree
import Slice.SymmetricGroup.Gram.Quintic.Global
import Slice.SymmetricGroup.Gram.Quartic.General
import Slice.SymmetricGroup.Gram.Quartic.FourPrefix

/-!
# Degree-six analytic influence at three-element prefixes

For a degree-`d` function `F` on `S_n` (`d ≥ 6`) with a layered normalized representation `a`
that is `ε`-pseudo-random, `original_quintic_higher_three_prefix_le` bounds the conditional
second moments, at a pair of ordered triples `(R, V)`, of the degree-5 layer and of the sum of
all layers of degree `≥ 6` by `2^(44+4d)·ε`. For `d = 6`,
`permAnalyticInfluence_sextic_three_prefix_le` bounds the analytic influence
`I^A_{R,V}` at ordered triples by `2^144·ε`: the three-prefix case of the comparison between
pseudo-randomness and analytic globalness in degree six.
-/

open Finset
open scoped BigOperators
noncomputable section
namespace Slice.SymmetricGroup
open AnalyticContraction

/-- For `d ≥ 6`, `n > 2^(19d)` and `F` an `ε`-pseudo-random function of degree `d` with layered
normalized representation `a`, the conditional second moments at ordered triples `(R, V)` of the
degree-5 layer and of the sum of the layers of degree `6, …, d` together are at most
`2^(44+4d)·ε`. -/
theorem original_quintic_higher_three_prefix_le {d n : ℕ} (hd : 6 ≤ d) (hn : 2^(19*d) < n)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ j, CoefficientArray j n)
    (hrep : IsLayeredNormalizedRepresentation d F a)
    {ε : ℝ} (hpr : IsPseudoRandomPerm d ε F) (R V : OrderedTuple 3 n) :
    permCondSq (coefficientRepresentation (a 5)) R V+
      permCondSq (fun π => ∑ j ∈ range (d-5), coefficientRepresentation (a (j+6)) π) R V ≤
        (2 : ℝ)^(44+4*d)*ε := by
  classical
  have hn5 : 2^95 < n :=
    (Nat.pow_le_pow_right (by norm_num) (by omega : 95 ≤ 19*d)).trans_lt hn
  have hn6 : 2^114 < n :=
    (Nat.pow_le_pow_right (by norm_num) (by omega : 114 ≤ 19*d)).trans_lt hn
  have hlarge : 2^80+3 ≤ n := by norm_num at hn6 ⊢; omega
  have hfour : 4*d ≤ n-1 := by
    calc
      _ ≤ 4*2^d := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
      _ = 2^(d+2) := by ring
      _ ≤ 2^(19*d) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ n-1 := by omega
  let R0 : OrderedTuple 0 n := ⟨Fin.elim0,by intro i; exact Fin.elim0 i⟩
  let N : ℝ := Fintype.card (Equiv.Perm (Fin n))
  let M : ℝ := Fintype.card (Equiv.Perm (Fin (n-3)))
  let E : ℝ := (∑ π : Equiv.Perm (Fin n), coefficientRepresentation (a 5) π^2)/N
  let I1 : ℝ := ∑ i : Fin 3, permAnalyticInfluenceLayer (by decide : 1 ≤ 5) (a 5)
    (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i))
  let I2 : ℝ := ∑ H : OrderedTuple 2 3, permAnalyticInfluenceLayer (by decide : 2 ≤ 5) (a 5)
    ⟨fun i => R.val (H.val i),R.property.comp H.property⟩
    ⟨fun i => V.val (H.val i),V.property.comp H.property⟩
  have hN : 0 < N := by dsimp only [N]; positivity
  have hM : 0 < M := by dsimp only [M]; positivity
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hI1 : 0 ≤ I1 := by
    apply sum_nonneg
    intro i hi
    unfold permAnalyticInfluenceLayer
    positivity
  have hglobal : (∑ π : Equiv.Perm (Fin n), F π^2)/N ≤ ε := by
    simpa [permCondSq,N] using permCondSq_le_of_pseudoRandomPerm (by omega : 0 ≤ d)
      (by omega : d ≤ n) hpr R0 R0
  have hε : 0 ≤ ε := (by positivity : 0 ≤ (∑ π : Equiv.Perm (Fin n), F π^2)/N).trans hglobal
  have hE5 : E ≤ ε :=
    (div_le_div_of_nonneg_right (layer_secondMoment_le (by omega : 5 ≤ d) F a hrep) hN.le).trans hglobal
  have hI (P Q : OrderedTuple 1 n) :
      permAnalyticInfluenceLayer (by decide : 1 ≤ 5) (a 5) P Q ≤ 2073600*ε := by
    obtain ⟨u,hu,P',Q',hsize,hbound⟩ := exists_coefficient_prefix_energy_le
      (by decide : 1 ≤ 5) (by decide : 1 ≤ 5) hn5 (a 5) (hrep.1 5) P Q
    have hsum := sum_le_sum (fun σ (hσ : σ ∈ (univ : Finset (Equiv.Perm (Fin 5)))) =>
      original_layer_singleton_prefix_le (by omega : 1 ≤ d) hfour (by omega : 5 ≤ d)
        (hu σ) F a hrep hpr (P' σ) (Q' σ))
    simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_perm,Fintype.card_fin] at hsum
    norm_num at hsum hbound
    linarith only [hbound,hsum]
  have hIsum : I1 ≤ 6220800*ε := by
    have hh := sum_le_sum (fun i (hi : i ∈ (univ : Finset (Fin 3))) =>
      hI (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i)))
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,
      show (3 : ℝ)*(2073600*ε)=6220800*ε by ring] using hh
  have h5energy (u : ℕ) (hu : u ≤ 2) (P Q : OrderedTuple u n) :
      permCondSq (coefficientRepresentation (a 5)) P Q ≤ (2 : ℝ)^33*ε := by
    by_cases hu1 : u ≤ 1
    · have hh := original_layer_singleton_prefix_le (by omega : 1 ≤ d) hfour (by omega : 5 ≤ d)
        hu1 F a hrep hpr P Q
      norm_num
      linarith only [hh,hε]
    · have hu2 : u=2 := by omega
      subst u
      have hh := original_quintic_higher_two_prefix_le (by omega : 5 ≤ d) hn F a hrep hpr P Q
      have ht : 0 ≤ permCondSq
          (fun π => ∑ j ∈ range (d-5), coefficientRepresentation (a (j+6)) π) P Q := by
        unfold permCondSq
        positivity
      linarith only [hh,ht]
  have hI2 (P Q : OrderedTuple 2 n) :
      permAnalyticInfluenceLayer (by decide : 2 ≤ 5) (a 5) P Q ≤ 115200*((2 : ℝ)^33*ε) := by
    obtain ⟨u,hu,P',Q',hsize,hbound⟩ := exists_coefficient_prefix_energy_le
      (by decide : 2 ≤ 5) (by decide : 1 ≤ 5) hn5 (a 5) (hrep.1 5) P Q
    have hsum := sum_le_sum (fun σ (hσ : σ ∈ (univ : Finset (Equiv.Perm (Fin 5)))) =>
      h5energy (u σ) (hu σ) (P' σ) (Q' σ))
    simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_perm,Fintype.card_fin] at hsum
    norm_num at hsum hbound ⊢
    linarith only [hbound,hsum]
  have hI2sum : I2 ≤ 691200*((2 : ℝ)^33*ε) := by
    have hh := sum_le_sum (fun H (hH : H ∈ (univ : Finset (OrderedTuple 2 3))) =>
      hI2 ⟨fun i => R.val (H.val i),R.property.comp H.property⟩
        ⟨fun i => V.val (H.val i),V.property.comp H.property⟩)
    simp only [sum_const,card_univ,nsmul_eq_mul] at hh
    norm_num [show Fintype.card (OrderedTuple 2 3)=6 by decide] at hh ⊢
    change I2 ≤ _ at hh
    linarith only [hh]
  obtain ⟨U,G,hG,hpoint,hU⟩ := exists_quintic_restriction_high_three_part_le
    (by omega : 20 ≤ n-3) (by omega : 3 ≤ n-3) (a 5) (hrep.1 5) R V
  have hmR : (2 : ℝ)^80 ≤ ((n-3 : ℕ) : ℝ) := by exact_mod_cast (show 2^80 ≤ n-3 by omega)
  have hm0 : (0 : ℝ) < ((n-3 : ℕ) : ℝ) := by positivity
  have hfrac3 : (2 : ℝ)^54*(3 : ℝ)^4/((n-3 : ℕ) : ℝ)^2 ≤ 1 := by
    apply (div_le_one (sq_pos_of_pos hm0)).mpr
    have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (2 : ℝ)^80) hmR 2
    norm_num at hsq ⊢
    linarith only [hsq]
  have hfrac4 : (2 : ℝ)^65*(3 : ℝ)^2/((n-3 : ℕ) : ℝ) ≤ 1 := by
    apply (div_le_one hm0).mpr
    norm_num at hmR ⊢
    linarith only [hmR]
  have hfracC : (2 : ℝ)^46*(3 : ℝ)^3/((n-3 : ℕ) : ℝ) ≤ 1 := by
    apply (div_le_one hm0).mpr
    norm_num at hmR ⊢
    linarith only [hmR]
  have hfactorE : ((2 : ℝ)^54*(3 : ℝ)^4/((n-3 : ℕ) : ℝ)^2+
      (2 : ℝ)^65*(3 : ℝ)^2/((n-3 : ℕ) : ℝ)+2^(3+1))*E ≤ 18*ε := by
    calc
      _ ≤ (1+1+2^(3+1))*E := by gcongr
      _ ≤ _ := by norm_num; linarith only [hE5]
  have hfactorI : ((2 : ℝ)^46*(3 : ℝ)^3/((n-3 : ℕ) : ℝ)+32*(3 : ℝ))*I1 ≤ 97*(6220800*ε) := by
    calc
      _ ≤ (1+32*(3 : ℝ))*I1 := by gcongr
      _ ≤ _ := by norm_num; linarith only [hIsum]
  have hUbound : (∑ π : Equiv.Perm (Fin (n-3)), U π^2)/M ≤ (2 : ℝ)^63*ε := by
    change _/M ≤ 6*((((2 : ℝ)^54*(3 : ℝ)^4/((n-3 : ℕ) : ℝ)^2+
      (2 : ℝ)^65*(3 : ℝ)^2/((n-3 : ℕ) : ℝ)+2^(3+1))*E)+
      (((2 : ℝ)^46*(3 : ℝ)^3/((n-3 : ℕ) : ℝ)+32*(3 : ℝ))*I1)+
      8*(3 : ℝ)^2*I2) at hU
    norm_num at hU hfactorE hfactorI hI2sum ⊢
    linarith only [hU,hfactorE,hfactorI,hI2sum,hε]
  let X : Equiv.Perm (Fin (n-3)) → ℝ := fun π => coefficientRepresentation (a 5) (prefixExtendPermutation R V π)
  let Y : Equiv.Perm (Fin (n-3)) → ℝ := fun π =>
    ∑ j ∈ range (d-5), coefficientRepresentation (a (j+6)) (prefixExtendPermutation R V π)
  have horth : (∑ π : Equiv.Perm (Fin (n-3)), G π*Y π)=0 := by
    simp only [Y,mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro j hj
    exact normalized_restriction_pairing_eq_zero (by omega : 3+2<j+6)
      (a (j+6)) (hrep.1 (j+6)) R V G hG
  have hpair : (∑ π : Equiv.Perm (Fin (n-3)), X π*Y π)=∑ π, U π*Y π := by
    simp only [X,hpoint,add_mul,sum_add_distrib]
    change (∑ π, U π*Y π)+(∑ π, G π*Y π)=_
    rw [horth,add_zero]
  have hyoung : -2*((∑ π : Equiv.Perm (Fin (n-3)), U π^2)/M)-
      (1/2)*((∑ π, Y π^2)/M) ≤ 2*((∑ π, X π*Y π)/M) := by
    have hh := sum_le_sum (fun π (hπ : π ∈ (univ : Finset (Equiv.Perm (Fin (n-3))))) =>
      quartic_cross_term_lower_bound (U π) (Y π))
    simp only [sum_sub_distrib,← mul_sum] at hh
    have hdiv := div_le_div_of_nonneg_right hh hM.le
    rw [hpair]
    convert hdiv using 1 <;> ring
  have hjoined := original_quartic_higher_three_prefix_le (by omega : 5 ≤ d) hn F a hrep hpr R V
  have hsplit : (fun π : Equiv.Perm (Fin n) => ∑ j ∈ range (d-4), coefficientRepresentation (a (j+5)) π) =
      fun π => coefficientRepresentation (a 5) π+∑ j ∈ range (d-5), coefficientRepresentation (a (j+6)) π := by
    funext π
    rw [show d-4=1+(d-5) by omega,sum_range_add]
    simp only [sum_range_one]
    have heq (j : ℕ) : coefficientRepresentation (a (1+j+5)) π =
        coefficientRepresentation (a (j+6)) π := by
      rw [show 1+j+5=j+6 by omega]
    simp_rw [heq]
  rw [hsplit] at hjoined
  have h4nonneg : 0 ≤ permCondSq (coefficientRepresentation (a 4)) R V := by unfold permCondSq; positivity
  have hXY : (∑ π : Equiv.Perm (Fin (n-3)), (X π+Y π)^2)/M ≤ (2 : ℝ)^(42+4*d)*ε := by
    have hh : permCondSq (fun π => coefficientRepresentation (a 5) π+
        ∑ j ∈ range (d-5), coefficientRepresentation (a (j+6)) π) R V ≤ (2 : ℝ)^(42+4*d)*ε := by
      linarith only [hjoined,h4nonneg]
    rw [permCondSq_eq_prefix_complement_mean] at hh
    exact hh
  have hidentity : (∑ π : Equiv.Perm (Fin (n-3)), (X π+Y π)^2)/M =
      (∑ π, X π^2)/M+(∑ π, Y π^2)/M+2*((∑ π, X π*Y π)/M) := by
    have hp (x y : ℝ) : (x+y)^2=x^2+y^2+2*(x*y) := by ring
    simp only [hp,sum_add_distrib,← mul_sum]
    ring
  rw [permCondSq_eq_prefix_complement_mean,permCondSq_eq_prefix_complement_mean]
  change (∑ π, X π^2)/M+(∑ π, Y π^2)/M ≤ _
  have hX : 0 ≤ (∑ π : Equiv.Perm (Fin (n-3)), X π^2)/M := by positivity
  have hscale : (2 : ℝ)^65*ε ≤ (2 : ℝ)^(42+4*d)*ε :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hε
  have hconst : (2 : ℝ)^(44+4*d)=4*(2 : ℝ)^(42+4*d) := by
    rw [show 44+4*d=(42+4*d)+2 by omega,pow_add]
    ring
  rw [hconst]
  have hC : 0 ≤ (2 : ℝ)^(42+4*d)*ε := by positivity
  norm_num at hUbound hscale
  linarith only [hXY,hidentity,hyoung,hUbound,hX,hscale,hC]

/-- For `n > 2^114` and `F` an `ε`-pseudo-random function of degree `6` with layered normalized
representation `a`, the analytic influence `permAnalyticInfluence 6 a R V` at every pair of
ordered triples is at most `2^144·ε`. -/
theorem permAnalyticInfluence_sextic_three_prefix_le {n : ℕ} (hn : 2^114 < n)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ j, CoefficientArray j n)
    (hrep : IsLayeredNormalizedRepresentation 6 F a)
    {ε : ℝ} (hpr : IsPseudoRandomPerm 6 ε F) (R V : OrderedTuple 3 n) :
    permAnalyticInfluence 6 a R V ≤ (2 : ℝ)^144*ε := by
  classical
  have hlarge : 32 ≤ n := by norm_num at hn; omega
  have hfour : 4*6 ≤ n-1 := by omega
  let R0 : OrderedTuple 0 n := ⟨Fin.elim0,by intro i; exact Fin.elim0 i⟩
  have hε : 0 ≤ ε := by
    have h := permCondSq_le_of_pseudoRandomPerm (by decide : 0 ≤ 6) (by omega : 6 ≤ n) hpr R0 R0
    exact (by unfold permCondSq; positivity : 0 ≤ permCondSq F R0 R0).trans h
  have henergy (k : ℕ) (hk : 3 ≤ k) (hkd : k ≤ 6) (u : ℕ) (hu : u ≤ 3)
      (P Q : OrderedTuple u n) : permCondSq (coefficientRepresentation (a k)) P Q ≤ (2 : ℝ)^108*ε := by
    by_cases hu1 : u ≤ 1
    · have hh := original_layer_singleton_prefix_le (by decide : 1 ≤ 6) hfour hkd hu1 F a hrep hpr P Q
      norm_num
      linarith only [hh,hε]
    · by_cases hk3 : k=3
      · subst k
        have hh := original_cubic_layer_prefix_le (by decide : 5 ≤ 6) hn (by omega : u ≤ 6) F a hrep hpr P Q
        norm_num at hh ⊢
        linarith only [hh,hε]
      · by_cases hk4 : k=4
        · subst k
          have hh := original_quartic_layer_prefix_le (by decide : 6 ≤ 6) hn
            (by omega : u ≤ 6) F a hrep hpr P Q
          exact hh
        · have hk5 : 5 ≤ k := by omega
          by_cases hu2 : u=2
          · subst u
            have hh := original_quintic_higher_two_prefix_le (by decide : 5 ≤ 6) hn F a hrep hpr P Q
            simp only [show (6 : ℕ)-5=1 by decide,sum_range_one] at hh
            have h5 : 0 ≤ permCondSq (coefficientRepresentation (a 5)) P Q := by unfold permCondSq; positivity
            have h6 : 0 ≤ permCondSq (coefficientRepresentation (a 6)) P Q := by unfold permCondSq; positivity
            norm_num at hh ⊢
            interval_cases k <;> linarith only [hh,h5,h6,hε]
          · have hu3 : u=3 := by omega
            subst u
            have hh := original_quintic_higher_three_prefix_le (by decide : 6 ≤ 6) hn F a hrep hpr P Q
            simp only [show (6 : ℕ)-5=1 by decide,sum_range_one] at hh
            have h5 : 0 ≤ permCondSq (coefficientRepresentation (a 5)) P Q := by unfold permCondSq; positivity
            have h6 : 0 ≤ permCondSq (coefficientRepresentation (a 6)) P Q := by unfold permCondSq; positivity
            norm_num at hh ⊢
            interval_cases k <;> linarith only [hh,h5,h6,hε]
  have hterm (k : ℕ) (hk : k ∈ range 7) :
      (if h : 3 ≤ k then permAnalyticInfluenceLayer h (a k) R V else 0) ≤
        4147200*((2 : ℝ)^108*ε) := by
    have hkd : k ≤ 6 := by have h := mem_range.mp hk; omega
    by_cases hk3 : 3 ≤ k
    · rw [dite_eq_left hk3]
      have hnk : 2^(19*k) < n :=
        (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left 19 hkd)).trans_lt hn
      obtain ⟨u,hu,P,Q,hsize,hbound⟩ := exists_coefficient_prefix_energy_le hk3 (by omega : 1 ≤ k)
        hnk (a k) (hrep.1 k) R V
      have hsum : (∑ σ : Equiv.Perm (Fin k), permCondSq (coefficientRepresentation (a k)) (P σ) (Q σ)) ≤
          (Nat.factorial k : ℝ)*((2 : ℝ)^108*ε) := by
        have h := sum_le_sum (fun σ (hσ : σ ∈ (univ : Finset (Equiv.Perm (Fin k)))) =>
          henergy k hk3 hkd (u σ) (hu σ) (P σ) (Q σ))
        simpa only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_perm,Fintype.card_fin] using h
      have hfac : (Nat.factorial k : ℝ) ≤ 720 := by exact_mod_cast (Nat.factorial_le hkd)
      calc
        _ ≤ 8*(Nat.factorial k : ℝ)*∑ σ : Equiv.Perm (Fin k),
            permCondSq (coefficientRepresentation (a k)) (P σ) (Q σ) := hbound
        _ ≤ 8*(Nat.factorial k : ℝ)*((Nat.factorial k : ℝ)*((2 : ℝ)^108*ε)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
        _ ≤ 8*720*(720*((2 : ℝ)^108*ε)) := by gcongr
        _ = _ := by ring
    · rw [dite_eq_right hk3]
      positivity
  unfold permAnalyticInfluence
  calc
    _ ≤ ∑ k ∈ range 7, 4147200*((2 : ℝ)^108*ε) := sum_le_sum hterm
    _ = (7*4147200*(2 : ℝ)^108)*ε := by simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) hε

end Slice.SymmetricGroup
