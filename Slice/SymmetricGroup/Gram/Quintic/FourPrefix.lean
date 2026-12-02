import Slice.SymmetricGroup.Gram.Quintic.HighTwo
import Slice.SymmetricGroup.Gram.Quintic.ThreePrefix
import Slice.SymmetricGroup.Gram.Prefix.FullHead
import Slice.SymmetricGroup.Gram.Prefix.SmallDegree

/-!
# The degree-five layer at four pairs, and degree-six analytic influences at four pairs

Let `F : S_n → ℝ` be `ε`-pseudo-random (Definition 2.8 of Braverman–Khot–Minzer, *On Rich 2-to-1
Games*) with a layered normalized representation `a`, and `2^(19d) < n`. This file proves:

* `original_quintic_higher_four_prefix_le`: for `d ≥ 6`, on every four-pair fiber the conditional
  second moments of `a 5` and of the sum of the layers of degree `≥ 6` add up to at most
  `2^(64+8d) ε`;
* `original_high_four_prefix_energy_le`: for `d = 6`, the analytic influence layers of `a 5` and
  `a 6` at four-element prefixes are at most `2^116 ε`;
* `permAnalyticInfluence_sextic_four_prefix_le`: for `d = 6`, the analytic influence `I^A_{R,V}`
  with `|R| = 4` is at most `2^144 ε`, one case of
  `exists_analyticallyGlobal_of_pseudoRandom_large` (Remark 6.7 of Filmus–Kindler–Lifshitz–Minzer,
  *Hypercontractivity on the symmetric group*).
-/

open Finset
open scoped BigOperators
noncomputable section
namespace Slice.SymmetricGroup
open AnalyticContraction

/-- For `d ≥ 6` and `2^(19d) < n`, on every four-pair fiber `π(R) = V` the conditional second
moments of the degree-5 layer and of the sum of the layers of degree `≥ 6` add up to at most
`2^(64+8d) ε`. In the cross term, the restricted quintic is split by
`exists_quintic_restriction_high_two_part_le` into a part of degree at most one, which is
orthogonal to the restricted higher layers, and a part of small energy, which Young's inequality
absorbs. -/
theorem original_quintic_higher_four_prefix_le {d n : ℕ} (hd : 6 ≤ d) (hn : 2^(19*d) < n)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ j, CoefficientArray j n)
    (hrep : IsLayeredNormalizedRepresentation d F a)
    {ε : ℝ} (hpr : IsPseudoRandomPerm d ε F) (R V : OrderedTuple 4 n) :
    permCondSq (coefficientRepresentation (a 5)) R V+
      permCondSq (fun π => ∑ j ∈ range (d-5), coefficientRepresentation (a (j+6)) π) R V ≤
        (2 : ℝ)^(64+8*d)*ε := by
  classical
  have hn5 : 2^95 < n :=
    (Nat.pow_le_pow_right (by norm_num) (by omega : 95 ≤ 19*d)).trans_lt hn
  have hn6 : 2^114 < n :=
    (Nat.pow_le_pow_right (by norm_num) (by omega : 114 ≤ 19*d)).trans_lt hn
  have hlarge : 2^80+4 ≤ n := by norm_num at hn6 ⊢; omega
  have hfour : 4*d ≤ n-1 := by
    calc
      _ ≤ 4*2^d := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
      _ = 2^(d+2) := by ring
      _ ≤ 2^(19*d) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ n-1 := by omega
  let R0 : OrderedTuple 0 n := ⟨Fin.elim0,by intro i; exact Fin.elim0 i⟩
  let N : ℝ := Fintype.card (Equiv.Perm (Fin n))
  let M : ℝ := Fintype.card (Equiv.Perm (Fin (n-4)))
  let E : ℝ := (∑ π : Equiv.Perm (Fin n), coefficientRepresentation (a 5) π^2)/N
  let I1 : ℝ := ∑ i : Fin 4, permAnalyticInfluenceLayer (by decide : 1 ≤ 5) (a 5)
    (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i))
  let I2 : ℝ := ∑ H : OrderedTuple 2 4, permAnalyticInfluenceLayer (by decide : 2 ≤ 5) (a 5)
    ⟨fun i => R.val (H.val i),R.property.comp H.property⟩
    ⟨fun i => V.val (H.val i),V.property.comp H.property⟩
  let I3 : ℝ := ∑ H : OrderedTuple 3 4, permAnalyticInfluenceLayer (by decide : 3 ≤ 5) (a 5)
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
  have hI2nonneg : 0 ≤ I2 := by
    apply sum_nonneg
    intro H hH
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
  have hIsum : I1 ≤ 8294400*ε := by
    have hh := sum_le_sum (fun i (hi : i ∈ (univ : Finset (Fin 4))) =>
      hI (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i)))
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,
      show (4 : ℝ)*(2073600*ε)=8294400*ε by ring] using hh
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
  have hI2sum : I2 ≤ 1382400*((2 : ℝ)^33*ε) := by
    have hh := sum_le_sum (fun H (hH : H ∈ (univ : Finset (OrderedTuple 2 4))) =>
      hI2 ⟨fun i => R.val (H.val i),R.property.comp H.property⟩
        ⟨fun i => V.val (H.val i),V.property.comp H.property⟩)
    simp only [sum_const,card_univ,nsmul_eq_mul] at hh
    norm_num [show Fintype.card (OrderedTuple 2 4)=12 by decide] at hh ⊢
    change I2 ≤ _ at hh
    linarith only [hh]
  have h5energy3 (u : ℕ) (hu : u ≤ 3) (P Q : OrderedTuple u n) :
      permCondSq (coefficientRepresentation (a 5)) P Q ≤ (2 : ℝ)^(44+4*d)*ε := by
    by_cases hu2 : u ≤ 2
    · exact (h5energy u hu2 P Q).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (by omega : 33 ≤ 44+4*d)) hε)
    · have hu3 : u=3 := by omega
      subst u
      have hh := original_quintic_higher_three_prefix_le hd hn F a hrep hpr P Q
      have ht : 0 ≤ permCondSq
          (fun π => ∑ j ∈ range (d-5), coefficientRepresentation (a (j+6)) π) P Q := by
        unfold permCondSq
        positivity
      linarith only [hh,ht]
  have hI3 (P Q : OrderedTuple 3 n) :
      permAnalyticInfluenceLayer (by decide : 3 ≤ 5) (a 5) P Q ≤
        115200*((2 : ℝ)^(44+4*d)*ε) := by
    obtain ⟨u,hu,P',Q',hsize,hbound⟩ := exists_coefficient_prefix_energy_le
      (by decide : 3 ≤ 5) (by decide : 1 ≤ 5) hn5 (a 5) (hrep.1 5) P Q
    have hsum := sum_le_sum (fun σ (hσ : σ ∈ (univ : Finset (Equiv.Perm (Fin 5)))) =>
      h5energy3 (u σ) (hu σ) (P' σ) (Q' σ))
    simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_perm,Fintype.card_fin] at hsum
    norm_num at hsum hbound ⊢
    linarith only [hbound,hsum]
  have hI3sum : I3 ≤ 2764800*((2 : ℝ)^(44+4*d)*ε) := by
    have hh := sum_le_sum (fun H (hH : H ∈ (univ : Finset (OrderedTuple 3 4))) =>
      hI3 ⟨fun i => R.val (H.val i),R.property.comp H.property⟩
        ⟨fun i => V.val (H.val i),V.property.comp H.property⟩)
    simp only [sum_const,card_univ,nsmul_eq_mul] at hh
    norm_num [show Fintype.card (OrderedTuple 3 4)=24 by decide] at hh
    change I3 ≤ _ at hh
    linarith only [hh]
  obtain ⟨U,G,hG,hpoint,hU⟩ := exists_quintic_restriction_high_two_part_le
    (by omega : 20 ≤ n-4) (by omega : 4 ≤ n-4) (a 5) (hrep.1 5) R V
  have hmR : (2 : ℝ)^80 ≤ ((n-4 : ℕ) : ℝ) := by exact_mod_cast (show 2^80 ≤ n-4 by omega)
  have hm0 : (0 : ℝ) < ((n-4 : ℕ) : ℝ) := by positivity
  have hfrac2 : (2 : ℝ)^43*(4 : ℝ)^6/((n-4 : ℕ) : ℝ)^3 ≤ 1 := by
    apply (div_le_one (pow_pos hm0 3)).mpr
    have hp := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (2 : ℝ)^80) hmR 3
    norm_num at hp ⊢
    linarith only [hp]
  have hfrac3 : (2 : ℝ)^54*(4 : ℝ)^4/((n-4 : ℕ) : ℝ)^2 ≤ 1 := by
    apply (div_le_one (sq_pos_of_pos hm0)).mpr
    have hp := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (2 : ℝ)^80) hmR 2
    norm_num at hp ⊢
    linarith only [hp]
  have hfrac4 : (2 : ℝ)^65*(4 : ℝ)^2/((n-4 : ℕ) : ℝ) ≤ 1 := by
    apply (div_le_one hm0).mpr
    norm_num at hmR ⊢
    linarith only [hmR]
  have hfracC2 : (2 : ℝ)^36*(4 : ℝ)^5/((n-4 : ℕ) : ℝ)^2 ≤ 1 := by
    apply (div_le_one (sq_pos_of_pos hm0)).mpr
    have hp := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (2 : ℝ)^80) hmR 2
    norm_num at hp ⊢
    linarith only [hp]
  have hfracC3 : (2 : ℝ)^46*(4 : ℝ)^3/((n-4 : ℕ) : ℝ) ≤ 1 := by
    apply (div_le_one hm0).mpr
    norm_num at hmR ⊢
    linarith only [hmR]
  have hfracQ2 : (2 : ℝ)^29*(4 : ℝ)^4/((n-4 : ℕ) : ℝ) ≤ 1 := by
    apply (div_le_one hm0).mpr
    norm_num at hmR ⊢
    linarith only [hmR]
  have hfactorE : ((2 : ℝ)^43*(4 : ℝ)^6/((n-4 : ℕ) : ℝ)^3+
      (2 : ℝ)^54*(4 : ℝ)^4/((n-4 : ℕ) : ℝ)^2+
      (2 : ℝ)^65*(4 : ℝ)^2/((n-4 : ℕ) : ℝ)+2^(4+1))*E ≤ 35*ε := by
    calc
      _ ≤ (1+1+1+2^(4+1))*E := by gcongr
      _ ≤ _ := by norm_num; linarith only [hE5]
  have hfactorI : ((2 : ℝ)^36*(4 : ℝ)^5/((n-4 : ℕ) : ℝ)^2+
      (2 : ℝ)^46*(4 : ℝ)^3/((n-4 : ℕ) : ℝ)+32*(4 : ℝ))*I1 ≤ 130*(8294400*ε) := by
    calc
      _ ≤ (1+1+32*(4 : ℝ))*I1 := by gcongr
      _ ≤ _ := by norm_num; linarith only [hIsum]
  have hfactorII : ((2 : ℝ)^29*(4 : ℝ)^4/((n-4 : ℕ) : ℝ)+8*(4 : ℝ)^2)*I2 ≤
      129*(1382400*((2 : ℝ)^33*ε)) := by
    calc
      _ ≤ (1+8*(4 : ℝ)^2)*I2 := by gcongr
      _ ≤ _ := by norm_num; linarith only [hI2sum]
  have hsmall : 10*(35*ε+130*(8294400*ε)+129*(1382400*((2 : ℝ)^33*ε))) ≤
      (2 : ℝ)^66*ε := by
    norm_num
    linarith only [hε]
  have htail : 10*(4 : ℝ)^3*I3 ≤ (2 : ℝ)^(75+4*d)*ε := by
    calc
      _ ≤ 10*(4 : ℝ)^3*(2764800*((2 : ℝ)^(44+4*d)*ε)) :=
        mul_le_mul_of_nonneg_left hI3sum (by positivity)
      _ = ((10*(4 : ℝ)^3*2764800)*(2 : ℝ)^(44+4*d))*ε := by ring
      _ ≤ ((2 : ℝ)^31*(2 : ℝ)^(44+4*d))*ε := by gcongr; norm_num
      _ = _ := by rw [← pow_add]; congr 2; omega
  have hUbound : (∑ π : Equiv.Perm (Fin (n-4)), U π^2)/M ≤ (2 : ℝ)^(76+4*d)*ε := by
    change _/M ≤ 10*((((2 : ℝ)^43*(4 : ℝ)^6/((n-4 : ℕ) : ℝ)^3+
      (2 : ℝ)^54*(4 : ℝ)^4/((n-4 : ℕ) : ℝ)^2+
      (2 : ℝ)^65*(4 : ℝ)^2/((n-4 : ℕ) : ℝ)+2^(4+1))*E)+
      (((2 : ℝ)^36*(4 : ℝ)^5/((n-4 : ℕ) : ℝ)^2+
        (2 : ℝ)^46*(4 : ℝ)^3/((n-4 : ℕ) : ℝ)+32*(4 : ℝ))*I1)+
      (((2 : ℝ)^29*(4 : ℝ)^4/((n-4 : ℕ) : ℝ)+8*(4 : ℝ)^2)*I2)+
      (4 : ℝ)^3*I3) at hU
    have hscale : (2 : ℝ)^66*ε ≤ (2 : ℝ)^(75+4*d)*ε :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hε
    have hconst : (2 : ℝ)^(76+4*d)=2*(2 : ℝ)^(75+4*d) := by
      rw [show 76+4*d=(75+4*d)+1 by omega,pow_add]
      ring
    rw [hconst]
    linarith only [hU,hfactorE,hfactorI,hfactorII,hsmall,htail,hscale]
  let X : Equiv.Perm (Fin (n-4)) → ℝ := fun π => coefficientRepresentation (a 5) (prefixExtendPermutation R V π)
  let Y : Equiv.Perm (Fin (n-4)) → ℝ := fun π =>
    ∑ j ∈ range (d-5), coefficientRepresentation (a (j+6)) (prefixExtendPermutation R V π)
  have horth : (∑ π : Equiv.Perm (Fin (n-4)), G π*Y π)=0 := by
    simp only [Y,mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro j hj
    exact normalized_restriction_pairing_eq_zero (by omega : 4+1<j+6)
      (a (j+6)) (hrep.1 (j+6)) R V G hG
  have hpair : (∑ π : Equiv.Perm (Fin (n-4)), X π*Y π)=∑ π, U π*Y π := by
    simp only [X,hpoint,add_mul,sum_add_distrib]
    change (∑ π, U π*Y π)+(∑ π, G π*Y π)=_
    rw [horth,add_zero]
  have hyoung : -2*((∑ π : Equiv.Perm (Fin (n-4)), U π^2)/M)-
      (1/2)*((∑ π, Y π^2)/M) ≤ 2*((∑ π, X π*Y π)/M) := by
    have hh := sum_le_sum (fun π (hπ : π ∈ (univ : Finset (Equiv.Perm (Fin (n-4))))) =>
      quartic_cross_term_lower_bound (U π) (Y π))
    simp only [sum_sub_distrib,← mul_sum] at hh
    have hdiv := div_le_div_of_nonneg_right hh hM.le
    rw [hpair]
    convert hdiv using 1 <;> ring
  have hjoined := original_quartic_higher_prefix_sum_sq_le (by omega : 5 ≤ d) hn
    (by omega : 4 ≤ d) F a hrep hpr R V
  have hquartic := original_quartic_layer_prefix_le hd hn (by omega : 4 ≤ d) F a hrep hpr R V
  have hsplit : (fun π : Equiv.Perm (Fin n) => ∑ j ∈ range (d-4), coefficientRepresentation (a (j+5)) π) =
      fun π => coefficientRepresentation (a 5) π+∑ j ∈ range (d-5), coefficientRepresentation (a (j+6)) π := by
    funext π
    rw [show d-4=1+(d-5) by omega,sum_range_add]
    simp only [sum_range_one]
    have heq (j : ℕ) : coefficientRepresentation (a (1+j+5)) π =
        coefficientRepresentation (a (j+6)) π := by
      rw [show 1+j+5=j+6 by omega]
    simp_rw [heq]
  have hsplitPoint (π : Equiv.Perm (Fin n)) := congrFun hsplit π
  simp_rw [hsplitPoint] at hjoined
  rw [permCondSq_eq_prefix_complement_mean] at hjoined hquartic
  have hXY : (∑ π : Equiv.Perm (Fin (n-4)), (X π+Y π)^2)/M ≤ (2 : ℝ)^(62+8*d)*ε := by
    let W (π : Equiv.Perm (Fin (n-4))) : ℝ := coefficientRepresentation (a 4) (prefixExtendPermutation R V π)
    have hsq (π : Equiv.Perm (Fin (n-4))) : (X π+Y π)^2 ≤
        2*(W π+(X π+Y π))^2+2*(W π)^2 := by
      nlinarith only [sq_nonneg (2*W π+X π+Y π)]
    have hsum := sum_le_sum (fun π (hπ : π ∈ (univ : Finset (Equiv.Perm (Fin (n-4))))) => hsq π)
    simp only [sum_add_distrib,← mul_sum] at hsum
    have hdiv := div_le_div_of_nonneg_right hsum hM.le
    have hj : (∑ π : Equiv.Perm (Fin (n-4)), (W π+(X π+Y π))^2)/M ≤ (2 : ℝ)^(39+4*d)*ε := hjoined
    have hq : (∑ π : Equiv.Perm (Fin (n-4)), (W π)^2)/M ≤ (2 : ℝ)^(60+8*d)*ε := hquartic
    have hscale : (2 : ℝ)^(39+4*d)*ε ≤ (2 : ℝ)^(60+8*d)*ε :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hε
    have hc : (2 : ℝ)^(62+8*d)=4*(2 : ℝ)^(60+8*d) := by
      rw [show 62+8*d=(60+8*d)+2 by omega,pow_add]
      ring
    rw [hc]
    have hdv : (∑ π : Equiv.Perm (Fin (n-4)), (X π+Y π)^2)/M ≤
        2*((∑ π, (W π+(X π+Y π))^2)/M)+2*((∑ π, (W π)^2)/M) := by
      convert hdiv using 1
      ring
    linarith only [hdv,hj,hq,hscale]
  have hidentity : (∑ π : Equiv.Perm (Fin (n-4)), (X π+Y π)^2)/M =
      (∑ π, X π^2)/M+(∑ π, Y π^2)/M+2*((∑ π, X π*Y π)/M) := by
    have hp (x y : ℝ) : (x+y)^2=x^2+y^2+2*(x*y) := by ring
    simp only [hp,sum_add_distrib,← mul_sum]
    ring
  rw [permCondSq_eq_prefix_complement_mean,permCondSq_eq_prefix_complement_mean]
  change (∑ π, X π^2)/M+(∑ π, Y π^2)/M ≤ _
  have hX : 0 ≤ (∑ π : Equiv.Perm (Fin (n-4)), X π^2)/M := by positivity
  have hscale : (2 : ℝ)^(78+4*d)*ε ≤ (2 : ℝ)^(62+8*d)*ε :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hε
  have hconst : (2 : ℝ)^(64+8*d)=4*(2 : ℝ)^(62+8*d) := by
    rw [show 64+8*d=(62+8*d)+2 by omega,pow_add]
    ring
  have hUfour : 4*((∑ π : Equiv.Perm (Fin (n-4)), U π^2)/M) ≤
      (2 : ℝ)^(62+8*d)*ε := by
    calc
      _ ≤ 4*((2 : ℝ)^(76+4*d)*ε) := mul_le_mul_of_nonneg_left hUbound (by norm_num)
      _ = (2 : ℝ)^(78+4*d)*ε := by
        rw [show 78+4*d=(76+4*d)+2 by omega,pow_add]
        ring
      _ ≤ _ := hscale
  rw [hconst]
  have hC : 0 ≤ (2 : ℝ)^(62+8*d)*ε := by positivity
  linarith only [hXY,hidentity,hyoung,hX,hUfour,hC]

/-- The influence of either of the two highest degree-six layers at up to three pairs,
obtained from the short-prefix moment bounds for the original layers. -/
theorem original_high_short_prefix_influence_le {k n s : ℕ}
    (hk : 5 ≤ k) (hkd : k ≤ 6) (hn : 2^114 < n) (hs : s ≤ 3)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ j, CoefficientArray j n)
    (hrep : IsLayeredNormalizedRepresentation 6 F a)
    {ε : ℝ} (hpr : IsPseudoRandomPerm 6 ε F) (R V : OrderedTuple s n) :
    permAnalyticInfluenceLayer (by omega : s ≤ k) (a k) R V ≤ 4147200*((2 : ℝ)^68*ε) := by
  classical
  have hlarge : 2^113+4 ≤ n := by norm_num at hn ⊢; omega
  have hdim : 6 ≤ n := by norm_num at hlarge; omega
  let B : ℝ := 4147200*((2 : ℝ)^68*ε)
  let R0 : OrderedTuple 0 n := ⟨Fin.elim0,by intro i; exact Fin.elim0 i⟩
  have hε : 0 ≤ ε := by
    have hh := permCondSq_le_of_pseudoRandomPerm (by decide : 0 ≤ 6) hdim hpr R0 R0
    exact (by unfold permCondSq; positivity : 0 ≤ permCondSq F R0 R0).trans hh
  have henergy (u : ℕ) (hu : u ≤ 3) (P Q : OrderedTuple u n) :
      permCondSq (coefficientRepresentation (a k)) P Q ≤ (2 : ℝ)^68*ε := by
    by_cases hu1 : u ≤ 1
    · have hh := original_layer_singleton_prefix_le (by decide : 1 ≤ 6)
        (by norm_num at hlarge; omega : 4*6 ≤ n-1) hkd hu1 F a hrep hpr P Q
      norm_num
      linarith only [hh,hε]
    · by_cases hu2 : u=2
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
        interval_cases k <;> linarith only [hh,h5,h6]
  have hI {u : ℕ} (hu : u ≤ 3) (P Q : OrderedTuple u n) :
      permAnalyticInfluenceLayer (by omega : u ≤ k) (a k) P Q ≤ B := by
    have hnk : 2^(19*k) < n :=
      (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left 19 hkd)).trans_lt hn
    obtain ⟨v,hv,P',Q',hsize,hbound⟩ := exists_coefficient_prefix_energy_le (by omega : u ≤ k)
      (by omega : 1 ≤ k) hnk (a k) (hrep.1 k) P Q
    have hsum : (∑ σ : Equiv.Perm (Fin k), permCondSq (coefficientRepresentation (a k)) (P' σ) (Q' σ)) ≤
        (Nat.factorial k : ℝ)*((2 : ℝ)^68*ε) := by
      have hh := sum_le_sum (fun σ (hσ : σ ∈ (univ : Finset (Equiv.Perm (Fin k)))) =>
        henergy (v σ) ((hv σ).trans hu) (P' σ) (Q' σ))
      simpa only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_perm,Fintype.card_fin] using hh
    have hfac : (Nat.factorial k : ℝ) ≤ 720 := by exact_mod_cast Nat.factorial_le hkd
    calc
      _ ≤ 8*(Nat.factorial k : ℝ)*∑ σ : Equiv.Perm (Fin k),
          permCondSq (coefficientRepresentation (a k)) (P' σ) (Q' σ) := hbound
      _ ≤ 8*(Nat.factorial k : ℝ)*((Nat.factorial k : ℝ)*((2 : ℝ)^68*ε)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ 8*720*(720*((2 : ℝ)^68*ε)) := by gcongr
      _ = _ := by dsimp only [B]; ring
  exact hI hs R V

/-- For `F` `ε`-pseudo-random with a layered normalized representation of degree 6, `2^114 < n`
and `k ∈ {5, 6}`, the analytic influence layer `I^A_{R,V}` of `a k` at four-element prefixes is at
most `2^116 ε`. The restriction of `a k` to the fiber `π(R) = V` is the sum of its fixed-head
parts; those with at most three heads are bounded by
`coefficientPrefixPart_secondMoment_le_small_degree`, so the four-head part has small mean square,
and `permAnalyticInfluenceLayer_le_full_head_mean` bounds the influence layer by it. -/
theorem original_high_four_prefix_energy_le {k n : ℕ} (hk : 5 ≤ k) (hkd : k ≤ 6) (hn : 2^114 < n)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ j, CoefficientArray j n)
    (hrep : IsLayeredNormalizedRepresentation 6 F a)
    {ε : ℝ} (hpr : IsPseudoRandomPerm 6 ε F) (R V : OrderedTuple 4 n) :
    permAnalyticInfluenceLayer (by omega : 4 ≤ k) (a k) R V ≤ (2 : ℝ)^116*ε := by
  classical
  have hlarge : 2^113+4 ≤ n := by norm_num at hn ⊢; omega
  have hdim : 6 ≤ n := by norm_num at hlarge; omega
  have hm : 2^113 ≤ n-4 := by omega
  have hbalance : n ≤ 2*(n-4) := by omega
  let M : ℝ := Fintype.card (Equiv.Perm (Fin (n-4)))
  let B : ℝ := 4147200*((2 : ℝ)^68*ε)
  have hM : 0 < M := by dsimp only [M]; positivity
  let R0 : OrderedTuple 0 n := ⟨Fin.elim0,by intro i; exact Fin.elim0 i⟩
  have hε : 0 ≤ ε := by
    have hh := permCondSq_le_of_pseudoRandomPerm (by decide : 0 ≤ 6) hdim hpr R0 R0
    exact (by unfold permCondSq; positivity : 0 ≤ permCondSq F R0 R0).trans hh
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hI {u : ℕ} (hu : u ≤ 3) (P Q : OrderedTuple u n) :
      permAnalyticInfluenceLayer (by omega : u ≤ k) (a k) P Q ≤ B :=
    original_high_short_prefix_influence_le hk hkd hn hu F a hrep hpr P Q
  have hheads {u : ℕ} (hu : u ≤ 3) :
      (∑ H : OrderedTuple u 4, permAnalyticInfluenceLayer (by omega : u ≤ k) (a k)
        ⟨fun i => R.val (H.val i),R.property.comp H.property⟩
        ⟨fun i => V.val (H.val i),V.property.comp H.property⟩) ≤ 64*B := by
    have hh := sum_le_sum (fun H (hH : H ∈ (univ : Finset (OrderedTuple u 4))) =>
      hI hu ⟨fun i => R.val (H.val i),R.property.comp H.property⟩
        ⟨fun i => V.val (H.val i),V.property.comp H.property⟩)
    simp only [sum_const,card_univ,nsmul_eq_mul] at hh
    have hc : Fintype.card (OrderedTuple u 4) ≤ 64 := by
      have hc := Fintype.card_le_of_injective (fun H : OrderedTuple u 4 => H.val) (fun P Q hh => Subtype.ext hh)
      simp only [Fintype.card_fun,Fintype.card_fin] at hc
      exact hc.trans ((Nat.pow_le_pow_right (by decide) hu).trans_eq (by decide : (4 : ℕ)^3=64))
    exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hB)
  have hX : permCondSq (coefficientRepresentation (a k)) R V ≤ (2 : ℝ)^112*ε := by
    have hh := original_quintic_higher_four_prefix_le (by decide : 6 ≤ 6) hn F a hrep hpr R V
    simp only [show (6 : ℕ)-5=1 by decide,sum_range_one] at hh
    have h5 : 0 ≤ permCondSq (coefficientRepresentation (a 5)) R V := by unfold permCondSq; positivity
    have h6 : 0 ≤ permCondSq (coefficientRepresentation (a 6)) R V := by unfold permCondSq; positivity
    norm_num at hh ⊢
    interval_cases k <;> linarith only [hh,h5,h6]
  have hzrep (d : ℕ) : coefficientRepresentation (0 : CoefficientArray d (n-4))=0 :=
    (coefficientRepresentationLinear d (n-4)).map_zero
  interval_cases k
  · let X : Equiv.Perm (Fin (n-4)) → ℝ :=
      fun π => coefficientRepresentation (a 5) (prefixExtendPermutation R V π)
    have hXnative : (∑ π : Equiv.Perm (Fin (n-4)), X π^2)/M ≤ (2 : ℝ)^112*ε := by
      rw [permCondSq_eq_prefix_complement_mean] at hX
      exact hX
    let P0 := coefficientRepresentation (coefficientPrefixPart (h := 0) (k := 5) (a 5) R V)
    let P1 := coefficientRepresentation (coefficientPrefixPart (h := 1) (k := 4) (a 5) R V)
    let P2 := coefficientRepresentation (coefficientPrefixPart (h := 2) (k := 3) (a 5) R V)
    let P3 := coefficientRepresentation (coefficientPrefixPart (h := 3) (k := 2) (a 5) R V)
    let L := coefficientRepresentation (coefficientPrefixPart (h := 4) (k := 1) (a 5) R V)
    have hP0 : (∑ π : Equiv.Perm (Fin (n-4)), P0 π^2)/M ≤ 256*(64*B) := by
      have hh := coefficientPrefixPart_secondMoment_le_small_degree (h := 0) (k := 5)
        (by decide) (by decide) (by decide) hm hbalance (a 5) (hrep.1 5) R V
      exact hh.trans (mul_le_mul_of_nonneg_left (hheads (by decide : 0 ≤ 3)) (by norm_num))
    have hP1 : (∑ π : Equiv.Perm (Fin (n-4)), P1 π^2)/M ≤ 256*(64*B) := by
      have hh := coefficientPrefixPart_secondMoment_le_small_degree (h := 1) (k := 4)
        (by decide) (by decide) (by decide) hm hbalance (a 5) (hrep.1 5) R V
      exact hh.trans (mul_le_mul_of_nonneg_left (hheads (by decide : 1 ≤ 3)) (by norm_num))
    have hP2 : (∑ π : Equiv.Perm (Fin (n-4)), P2 π^2)/M ≤ 256*(64*B) := by
      have hh := coefficientPrefixPart_secondMoment_le_small_degree (h := 2) (k := 3)
        (by decide) (by decide) (by decide) hm hbalance (a 5) (hrep.1 5) R V
      exact hh.trans (mul_le_mul_of_nonneg_left (hheads (by decide : 2 ≤ 3)) (by norm_num))
    have hP3 : (∑ π : Equiv.Perm (Fin (n-4)), P3 π^2)/M ≤ 256*(64*B) := by
      have hh := coefficientPrefixPart_secondMoment_le_small_degree (h := 3) (k := 2)
        (by decide) (by decide) (by decide) hm hbalance (a 5) (hrep.1 5) R V
      exact hh.trans (mul_le_mul_of_nonneg_left (hheads (by decide : 3 ≤ 3)) (by norm_num))
    have hz5 : coefficientPrefixPart (h := 5) (k := 0) (a 5) R V=0 :=
      coefficientPrefixPart_eq_zero_of_lt (h := 5) (t := 0) (s := 4) (by decide : 4<5) (a 5) R V
    have hpoint (π : Equiv.Perm (Fin (n-4))) : X π=P0 π+P1 π+P2 π+P3 π+L π := by
      have hh := coefficientRepresentation_prefix_parts (a 5) (hrep.1 5).coordinateSymmetric R V π
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at hh
      change X π=P0 π+(P1 π+(P2 π+(P3 π+(L π+(coefficientRepresentation (coefficientPrefixPart (h := 5) (k := 0) (a 5) R V) π))))) at hh
      simpa only [hz5,hzrep,Pi.zero_apply,add_zero,add_assoc] using hh
    have hsq (π : Equiv.Perm (Fin (n-4))) : L π^2 ≤
        5*(X π^2+P0 π^2+P1 π^2+P2 π^2+P3 π^2) := by
      have hc := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin 5)))
        (f := ![X π,-P0 π,-P1 π,-P2 π,-P3 π])
      norm_num [Fin.sum_univ_succ] at hc
      have heq : L π=X π-P0 π-P1 π-P2 π-P3 π := by linarith only [hpoint π]
      rw [heq]
      nlinarith only [hc]
    have hsum := sum_le_sum (fun π (hπ : π ∈ (univ : Finset (Equiv.Perm (Fin (n-4))))) => hsq π)
    simp only [sum_add_distrib,← mul_sum] at hsum
    have hdiv := div_le_div_of_nonneg_right hsum hM.le
    have hscalar : 5*((2 : ℝ)^112*ε+4*(256*(64*B))) ≤ (2 : ℝ)^115*ε := by
      dsimp only [B]
      norm_num
      linarith only [hε]
    have hL : (∑ π : Equiv.Perm (Fin (n-4)), L π^2)/M ≤ (2 : ℝ)^115*ε := by
      calc
        _ ≤ 5*((∑ π : Equiv.Perm (Fin (n-4)), X π^2)/M+
          (∑ π, P0 π^2)/M+(∑ π, P1 π^2)/M+(∑ π, P2 π^2)/M+(∑ π, P3 π^2)/M) := by
            convert hdiv using 1
            ring
        _ ≤ 5*((2 : ℝ)^112*ε+256*(64*B)+256*(64*B)+256*(64*B)+256*(64*B)) := by gcongr
        _ ≤ _ := by
          convert hscalar using 1
          ring
    have hi := permAnalyticInfluenceLayer_le_full_head_mean (h := 4) (t := 1)
      (by omega) (by omega) (a 5) (hrep.1 5) R V
    change permAnalyticInfluenceLayer (by decide : 4 ≤ 5) (a 5) R V ≤
      (Nat.factorial 1 : ℝ)*((∑ π : Equiv.Perm (Fin (n-4)), L π^2)/M) at hi
    norm_num at hi hL ⊢
    linarith only [hi,hL,hε]
  · let X : Equiv.Perm (Fin (n-4)) → ℝ :=
      fun π => coefficientRepresentation (a 6) (prefixExtendPermutation R V π)
    have hXnative : (∑ π : Equiv.Perm (Fin (n-4)), X π^2)/M ≤ (2 : ℝ)^112*ε := by
      rw [permCondSq_eq_prefix_complement_mean] at hX
      exact hX
    let P0 := coefficientRepresentation (coefficientPrefixPart (h := 0) (k := 6) (a 6) R V)
    let P1 := coefficientRepresentation (coefficientPrefixPart (h := 1) (k := 5) (a 6) R V)
    let P2 := coefficientRepresentation (coefficientPrefixPart (h := 2) (k := 4) (a 6) R V)
    let P3 := coefficientRepresentation (coefficientPrefixPart (h := 3) (k := 3) (a 6) R V)
    let L := coefficientRepresentation (coefficientPrefixPart (h := 4) (k := 2) (a 6) R V)
    have hP0 : (∑ π : Equiv.Perm (Fin (n-4)), P0 π^2)/M ≤ 256*(64*B) := by
      have hh := coefficientPrefixPart_secondMoment_le_small_degree (h := 0) (k := 6)
        (by decide) (by decide) (by decide) hm hbalance (a 6) (hrep.1 6) R V
      exact hh.trans (mul_le_mul_of_nonneg_left (hheads (by decide : 0 ≤ 3)) (by norm_num))
    have hP1 : (∑ π : Equiv.Perm (Fin (n-4)), P1 π^2)/M ≤ 256*(64*B) := by
      have hh := coefficientPrefixPart_secondMoment_le_small_degree (h := 1) (k := 5)
        (by decide) (by decide) (by decide) hm hbalance (a 6) (hrep.1 6) R V
      exact hh.trans (mul_le_mul_of_nonneg_left (hheads (by decide : 1 ≤ 3)) (by norm_num))
    have hP2 : (∑ π : Equiv.Perm (Fin (n-4)), P2 π^2)/M ≤ 256*(64*B) := by
      have hh := coefficientPrefixPart_secondMoment_le_small_degree (h := 2) (k := 4)
        (by decide) (by decide) (by decide) hm hbalance (a 6) (hrep.1 6) R V
      exact hh.trans (mul_le_mul_of_nonneg_left (hheads (by decide : 2 ≤ 3)) (by norm_num))
    have hP3 : (∑ π : Equiv.Perm (Fin (n-4)), P3 π^2)/M ≤ 256*(64*B) := by
      have hh := coefficientPrefixPart_secondMoment_le_small_degree (h := 3) (k := 3)
        (by decide) (by decide) (by decide) hm hbalance (a 6) (hrep.1 6) R V
      exact hh.trans (mul_le_mul_of_nonneg_left (hheads (by decide : 3 ≤ 3)) (by norm_num))
    have hz5 : coefficientPrefixPart (h := 5) (k := 1) (a 6) R V=0 :=
      coefficientPrefixPart_eq_zero_of_lt (h := 5) (t := 1) (s := 4) (by decide : 4<5) (a 6) R V
    have hz6 : coefficientPrefixPart (h := 6) (k := 0) (a 6) R V=0 :=
      coefficientPrefixPart_eq_zero_of_lt (h := 6) (t := 0) (s := 4) (by decide : 4<6) (a 6) R V
    have hpoint (π : Equiv.Perm (Fin (n-4))) : X π=P0 π+P1 π+P2 π+P3 π+L π := by
      have hh := coefficientRepresentation_prefix_parts (a 6) (hrep.1 6).coordinateSymmetric R V π
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at hh
      change X π=P0 π+(P1 π+(P2 π+(P3 π+(L π+(coefficientRepresentation (coefficientPrefixPart (h := 5) (k := 1) (a 6) R V) π+(coefficientRepresentation (coefficientPrefixPart (h := 6) (k := 0) (a 6) R V) π)))))) at hh
      simpa only [hz5,hz6,hzrep,Pi.zero_apply,add_zero,add_assoc] using hh
    have hsq (π : Equiv.Perm (Fin (n-4))) : L π^2 ≤
        5*(X π^2+P0 π^2+P1 π^2+P2 π^2+P3 π^2) := by
      have hc := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin 5)))
        (f := ![X π,-P0 π,-P1 π,-P2 π,-P3 π])
      norm_num [Fin.sum_univ_succ] at hc
      have heq : L π=X π-P0 π-P1 π-P2 π-P3 π := by linarith only [hpoint π]
      rw [heq]
      nlinarith only [hc]
    have hsum := sum_le_sum (fun π (hπ : π ∈ (univ : Finset (Equiv.Perm (Fin (n-4))))) => hsq π)
    simp only [sum_add_distrib,← mul_sum] at hsum
    have hdiv := div_le_div_of_nonneg_right hsum hM.le
    have hscalar : 5*((2 : ℝ)^112*ε+4*(256*(64*B))) ≤ (2 : ℝ)^115*ε := by
      dsimp only [B]
      norm_num
      linarith only [hε]
    have hL : (∑ π : Equiv.Perm (Fin (n-4)), L π^2)/M ≤ (2 : ℝ)^115*ε := by
      calc
        _ ≤ 5*((∑ π : Equiv.Perm (Fin (n-4)), X π^2)/M+
          (∑ π, P0 π^2)/M+(∑ π, P1 π^2)/M+(∑ π, P2 π^2)/M+(∑ π, P3 π^2)/M) := by
            convert hdiv using 1
            ring
        _ ≤ 5*((2 : ℝ)^112*ε+256*(64*B)+256*(64*B)+256*(64*B)+256*(64*B)) := by gcongr
        _ ≤ _ := by
          convert hscalar using 1
          ring
    have hi := permAnalyticInfluenceLayer_le_full_head_mean (h := 4) (t := 2)
      (by omega) (by omega) (a 6) (hrep.1 6) R V
    change permAnalyticInfluenceLayer (by decide : 4 ≤ 6) (a 6) R V ≤
      (Nat.factorial 2 : ℝ)*((∑ π : Equiv.Perm (Fin (n-4)), L π^2)/M) at hi
    norm_num at hi hL ⊢
    linarith only [hi,hL,hε]

/-- For `F` `ε`-pseudo-random with a layered normalized representation of degree 6 and
`2^114 < n`, the analytic influence `I^A_{R,V}` with `|R| = |V| = 4` is at most `2^144 ε`. -/
theorem permAnalyticInfluence_sextic_four_prefix_le {n : ℕ} (hn : 2^114 < n)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ j, CoefficientArray j n)
    (hrep : IsLayeredNormalizedRepresentation 6 F a)
    {ε : ℝ} (hpr : IsPseudoRandomPerm 6 ε F) (R V : OrderedTuple 4 n) :
    permAnalyticInfluence 6 a R V ≤ (2 : ℝ)^144*ε := by
  classical
  have hlarge : 32 ≤ n := by norm_num at hn; omega
  let R0 : OrderedTuple 0 n := ⟨Fin.elim0,by intro i; exact Fin.elim0 i⟩
  have hε : 0 ≤ ε := by
    have hh := permCondSq_le_of_pseudoRandomPerm (by decide : 0 ≤ 6) (by omega : 6 ≤ n) hpr R0 R0
    exact (by unfold permCondSq; positivity : 0 ≤ permCondSq F R0 R0).trans hh
  have h4 : permAnalyticInfluenceLayer (by decide : 4 ≤ 4) (a 4) R V ≤
      4608*((2 : ℝ)^108*ε) := by
    have hn4 : 2^76 < n :=
      (Nat.pow_le_pow_right (by norm_num) (by decide : 76 ≤ 114)).trans_lt hn
    obtain ⟨u,hu,P,Q,hsize,hbound⟩ := exists_coefficient_prefix_energy_le
      (by decide : 4 ≤ 4) (by decide : 1 ≤ 4) hn4 (a 4) (hrep.1 4) R V
    have hsum := sum_le_sum (fun σ (hσ : σ ∈ (univ : Finset (Equiv.Perm (Fin 4)))) =>
      original_quartic_layer_prefix_le (by decide : 6 ≤ 6) hn
        ((hu σ).trans (by decide : 4 ≤ 6)) F a hrep hpr (P σ) (Q σ))
    simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_perm,Fintype.card_fin] at hsum
    norm_num at hsum hbound ⊢
    linarith only [hbound,hsum]
  have h5 := original_high_four_prefix_energy_le (k := 5) (by decide) (by decide) hn F a hrep hpr R V
  have h6 := original_high_four_prefix_energy_le (k := 6) (by decide) (by decide) hn F a hrep hpr R V
  have heq : permAnalyticInfluence 6 a R V =
      permAnalyticInfluenceLayer (by decide : 4 ≤ 4) (a 4) R V+
      permAnalyticInfluenceLayer (by decide : 4 ≤ 5) (a 5) R V+
      permAnalyticInfluenceLayer (by decide : 4 ≤ 6) (a 6) R V := by
    simp [permAnalyticInfluence,sum_range_succ]
  have hsharp : permAnalyticInfluence 6 a R V ≤ (2 : ℝ)^122*ε := by
    rw [heq]
    norm_num at h4 h5 h6 ⊢
    linarith only [h4,h5,h6,hε]
  exact hsharp.trans (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ)^122 ≤ 2^144) hε)

end Slice.SymmetricGroup
