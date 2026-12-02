import Slice.SymmetricGroup.Gram.Quartic.HighTwo
import Slice.SymmetricGroup.Gram.Quartic.Global

/-!
# Degree-five analytic influences at three pairs

Let `F : S_n → ℝ` be `ε`-pseudo-random (Definition 2.8 of Braverman–Khot–Minzer, *On Rich 2-to-1
Games*) with a layered normalized representation `a` of degree 5, and `2^95 < n`. On every
three-pair fiber, the conditional second moments of `a 4` and `a 5` add up to at most `2^55 ε`
(`original_quartic_quintic_three_prefix_le`), and the analytic influence `I^A_{R,V}` with `|R| = 3`
is at most `2^100 ε` (`permAnalyticInfluence_quintic_three_prefix_le`). The latter is one case of
`exists_analyticallyGlobal_of_pseudoRandom_large` (Remark 6.7 of Filmus–Kindler–Lifshitz–Minzer,
*Hypercontractivity on the symmetric group*).
-/

namespace Slice.SymmetricGroup
open Finset AnalyticContraction
open scoped BigOperators
noncomputable section

/-- At total degree five (with `2^95 < n`), on every three-pair fiber `π(R) = V` the conditional
second moments of the layers `a 4` and `a 5` add up to at most `2^55 ε`. The proof bounds the
conditional moment of `a 4 + a 5` and controls the cross term by splitting the restricted quartic
with `exists_quartic_restriction_high_two_part_le` into a part of degree at most one, orthogonal
to the restricted quintic, and a part of small energy. -/
theorem original_quartic_quintic_three_prefix_le {n : ℕ} (hn : 2^95 < n)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ j, CoefficientArray j n)
    (hrep : IsLayeredNormalizedRepresentation 5 F a)
    {ε : ℝ} (hpr : IsPseudoRandomPerm 5 ε F) (R V : OrderedTuple 3 n) :
    permCondSq (coefficientRepresentation (a 4)) R V+
      permCondSq (coefficientRepresentation (a 5)) R V ≤ (2 : ℝ)^55*ε := by
  classical
  let d : ℕ := 5
  have hd : 4 ≤ d := by decide
  have hnd : 2^(19*d)<n := hn
  have hn4 : 2^76 < n := (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left 19 hd)).trans_lt hnd
  have hlarge : 1236950581251 ≤ n := by norm_num at hn4; norm_num at hn; omega
  have hfour : 4*d ≤ n-1 := by
    calc
      _ ≤ 4*2^d := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
      _ = 2^(d+2) := by ring
      _ ≤ 2^(19*d) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ n-1 := by omega
  let R0 : OrderedTuple 0 n := ⟨Fin.elim0,by intro i; exact Fin.elim0 i⟩
  let N : ℝ := Fintype.card (Equiv.Perm (Fin n))
  let M : ℝ := Fintype.card (Equiv.Perm (Fin (n-3)))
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
  have hE4 : (∑ π : Equiv.Perm (Fin n), coefficientRepresentation (a 4) π^2)/N ≤ ε :=
    (div_le_div_of_nonneg_right (layer_secondMoment_le (by omega : 4 ≤ d) F a hrep) hN.le).trans hglobal
  have hlin : IsPseudoRandomPerm 1 (18*ε) (coefficientRepresentation (a 1)) := by
    intro P Q
    exact original_layer_singleton_prefix_le (by omega : 1 ≤ d) hfour (by omega : 1 ≤ d)
      le_rfl F a hrep hpr P Q
  have hlinear := permCondSq_linear_amplified (by decide : 1 ≤ 3) (by omega : 2*3 ≤ n)
    (coefficientRepresentation_mem_permDegreeLE (a 1)) hlin R V
  norm_num at hlinear
  have hquad := original_quadratic_layer_prefix_le (by decide : 4 ≤ 5) hn (by decide : 3 ≤ 5) F a hrep hpr R V
  have hcubic := original_cubic_layer_prefix_le (by decide : 5 ≤ 5) hn
    (by decide : 3 ≤ 5) F a hrep hpr R V
  have hI (P Q : OrderedTuple 1 n) :
      permAnalyticInfluenceLayer (by decide : 1 ≤ 4) (a 4) P Q ≤ 82944*ε := by
    obtain ⟨u,hu,P',Q',hsize,hbound⟩ := exists_coefficient_prefix_energy_le
      (by decide : 1 ≤ 4) (by decide : 1 ≤ 4)
      (by simpa using hn4 : 2^(19*4) < n) (a 4) (hrep.1 4) P Q
    have hsum := sum_le_sum (fun σ (hσ : σ ∈ (univ : Finset (Equiv.Perm (Fin 4)))) =>
      original_layer_singleton_prefix_le (by omega : 1 ≤ d) hfour (by omega : 4 ≤ d)
        (hu σ) F a hrep hpr (P' σ) (Q' σ))
    simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_perm,Fintype.card_fin] at hsum
    norm_num at hsum hbound
    linarith only [hbound,hsum]
  have hIsum : (∑ i : Fin 3, permAnalyticInfluenceLayer (by decide : 1 ≤ 4) (a 4)
      (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i))) ≤ 248832*ε := by
    have h := sum_le_sum (fun i (hi : i ∈ (univ : Finset (Fin 3))) =>
      hI (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i)))
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,show (3 : ℝ)*(82944*ε)=248832*ε by ring] using h
  have hI2 (P Q : OrderedTuple 2 n) :
      permAnalyticInfluenceLayer (by decide : 2 ≤ 4) (a 4) P Q ≤ 4608*((2 : ℝ)^27*ε) := by
    obtain ⟨u,hu,P',Q',hsize,hbound⟩ := exists_coefficient_prefix_energy_le
      (by decide : 2 ≤ 4) (by decide : 1 ≤ 4) hn4 (a 4) (hrep.1 4) P Q
    have henergy (v : ℕ) (hv : v ≤ 2) (A B : OrderedTuple v n) :
        permCondSq (coefficientRepresentation (a 4)) A B ≤ (2 : ℝ)^27*ε := by
      by_cases hv1 : v ≤ 1
      · have h := original_layer_singleton_prefix_le (by decide : 1 ≤ 5)
          (by dsimp [d] at hfour; exact hfour) (by decide : 4 ≤ 5) hv1 F a hrep hpr A B
        norm_num
        linarith only [h,hε]
      · have hv2 : v=2 := by omega
        subst v
        have h := original_quartic_higher_two_prefix_le (by decide : 4 ≤ 5) hn F a hrep hpr A B
        have hpos : 0 ≤ permCondSq
            (fun π => ∑ j ∈ range (5-4), coefficientRepresentation (a (j+5)) π) A B := by
          unfold permCondSq
          positivity
        linarith only [h,hpos]
    have hsum := sum_le_sum (fun σ (hσ : σ ∈ (univ : Finset (Equiv.Perm (Fin 4)))) =>
      henergy (u σ) (hu σ) (P' σ) (Q' σ))
    simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_perm,Fintype.card_fin] at hsum
    norm_num at hsum hbound ⊢
    linarith only [hbound,hsum]
  have hI2sum : (∑ P : OrderedTuple 2 3, permAnalyticInfluenceLayer (by decide : 2 ≤ 4) (a 4)
      ⟨fun q => R.val (P.val q),R.property.comp P.property⟩
      ⟨fun q => V.val (P.val q),V.property.comp P.property⟩) ≤ 27648*((2 : ℝ)^27*ε) := by
    have h := sum_le_sum (fun P (hP : P ∈ (univ : Finset (OrderedTuple 2 3))) =>
      hI2 ⟨fun q => R.val (P.val q),R.property.comp P.property⟩
        ⟨fun q => V.val (P.val q),V.property.comp P.property⟩)
    norm_num [show Fintype.card (OrderedTuple 2 3)=6 by decide] at h ⊢
    linarith only [h]
  obtain ⟨U,G,hG,hpoint,hU⟩ := exists_quartic_restriction_high_two_part_le (by omega : 16 ≤ n-3)
    (by omega : 3 ≤ n-3) (a 4) (hrep.1 4) R V
  have hfrac : (2 : ℝ)^37*3^2/((n-3 : ℕ) : ℝ) ≤ 1 := by
    apply (div_le_iff₀ (by exact_mod_cast (show 0 < n-3 by omega))).mpr
    norm_num
    exact_mod_cast (show 1236950581248 ≤ n-3 by omega)
  have hUbound : (∑ π : Equiv.Perm (Fin (n-3)), U π^2)/M ≤ (2 : ℝ)^50*ε := by
    let E : ℝ := (∑ π : Equiv.Perm (Fin n), coefficientRepresentation (a 4) π^2)/N
    have hE : 0 ≤ E := by dsimp [E]; positivity
    have hfactor : ((2 : ℝ)^28*3^2+(2 : ℝ)^37*3^2/((n-3 : ℕ) : ℝ)+6144+(2 : ℝ)^27*3^3)*E ≤
        ((2 : ℝ)^28*3^2+1+6144+(2 : ℝ)^27*3^3)*ε := by
      calc
        _ ≤ ((2 : ℝ)^28*3^2+1+6144+(2 : ℝ)^27*3^3)*E :=
          mul_le_mul_of_nonneg_right (by linarith only [hfrac]) hE
        _ ≤ _ := by change E ≤ ε at hE4; gcongr
    change _/M ≤ 6*((((2 : ℝ)^28*(3 : ℝ)^2+
      ((2 : ℝ)^37*(3 : ℝ)^2)/((n-3 : ℕ) : ℝ)+6144+
      (2 : ℝ)^27*(3 : ℝ)^3)*E)+16*(3 : ℝ)*_+2*(3 : ℝ)^2*_) at hU
    norm_num at hU hfactor hI2sum ⊢
    linarith only [hU,hfactor,hIsum,hI2sum,hε]
  let X : Equiv.Perm (Fin (n-3)) → ℝ := fun π => coefficientRepresentation (a 4) (prefixExtendPermutation R V π)
  let Y : Equiv.Perm (Fin (n-3)) → ℝ := fun π =>
    coefficientRepresentation (a 5) (prefixExtendPermutation R V π)
  have horth : (∑ π : Equiv.Perm (Fin (n-3)), G π*Y π)=0 :=
    normalized_restriction_pairing_eq_zero (by decide : 3+1<5) (a 5) (hrep.1 5) R V G hG
  have hpair : (∑ π : Equiv.Perm (Fin (n-3)), X π*Y π)=∑ π, U π*Y π := by
    simp only [X,hpoint,add_mul,sum_add_distrib]
    change (∑ π, U π*Y π)+(∑ π, G π*Y π)=_
    rw [horth,add_zero]
  have hyoung : -2*((∑ π : Equiv.Perm (Fin (n-3)), U π^2)/M)-
      (1/2)*((∑ π, Y π^2)/M) ≤ 2*((∑ π, X π*Y π)/M) := by
    have hs := sum_le_sum (fun π (hπ : π ∈ (univ : Finset (Equiv.Perm (Fin (n-3))))) =>
      show -2*U π^2-(1/2)*Y π^2 ≤ 2*(U π*Y π) by nlinarith [sq_nonneg (2*U π+Y π)])
    simp only [sum_sub_distrib,← mul_sum] at hs
    have hd := div_le_div_of_nonneg_right hs hM.le
    rw [hpair]
    convert hd using 1 <;> ring
  have hF (π : Equiv.Perm (Fin n)) : F π=c+coefficientRepresentation (a 1) π+
      coefficientRepresentation (a 2) π+coefficientRepresentation (a 3) π+coefficientRepresentation (a 4) π+
        coefficientRepresentation (a 5) π := by
    have h := congrFun hrep.2 π
    simp only [Finset.sum_apply] at h
    rw [show d+1=5+(d-4) by omega,sum_range_add] at h
    simp only [sum_range_succ,sum_range_zero,zero_add,hc] at h
    have heq (j : ℕ) : coefficientRepresentation (a (5+j)) π = coefficientRepresentation (a (j+5)) π := by rw [Nat.add_comm 5 j]
    simp_rw [heq] at h
    simpa only [d,show (5 : ℕ)-4=1 by decide,sum_range_one,Nat.zero_add] using h
  have hsq (π : Equiv.Perm (Fin (n-3))) : (X π+Y π)^2 ≤
      5*F (prefixExtendPermutation R V π)^2+5*c^2+
        5*coefficientRepresentation (a 1) (prefixExtendPermutation R V π)^2+
          5*coefficientRepresentation (a 2) (prefixExtendPermutation R V π)^2+
            5*coefficientRepresentation (a 3) (prefixExtendPermutation R V π)^2 := by
    let ρ := prefixExtendPermutation R V π
    have h := hF ρ
    have hxy : X π+Y π = F ρ-c-coefficientRepresentation (a 1) ρ-
        coefficientRepresentation (a 2) ρ-coefficientRepresentation (a 3) ρ := by
      dsimp only [X,Y,ρ]
      linarith only [h]
    rw [hxy]
    have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin 5)))
      (f := ![F ρ,-c,-coefficientRepresentation (a 1) ρ,-coefficientRepresentation (a 2) ρ,-coefficientRepresentation (a 3) ρ])
    norm_num [Fin.sum_univ_succ] at hcs
    nlinarith only [hcs]
  have hsum := sum_le_sum (fun π (hπ : π ∈ (univ : Finset (Equiv.Perm (Fin (n-3))))) => hsq π)
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at hsum
  have hdiv := div_le_div_of_nonneg_right hsum hM.le
  have hsmall := permCondSq_le_of_pseudoRandomPerm (by decide : 3 ≤ 5) (by omega : 5 ≤ n) hpr R V
  simp only [permCondSq_eq_prefix_complement_mean] at hsmall hlinear hquad hcubic ⊢
  have hEY : (∑ π : Equiv.Perm (Fin (n-3)), (X π+Y π)^2)/M ≤ (2 : ℝ)^52*ε := by
    change _/M ≤ (5*(∑ π, F (prefixExtendPermutation R V π)^2)+5*(M*c^2)+
      5*(∑ π, coefficientRepresentation (a 1) (prefixExtendPermutation R V π)^2)+
      5*(∑ π, coefficientRepresentation (a 2) (prefixExtendPermutation R V π)^2)+
      5*(∑ π, coefficientRepresentation (a 3) (prefixExtendPermutation R V π)^2))/M at hdiv
    have hform (x y z w : ℝ) : (5*x+5*(M*c^2)+5*y+5*z+5*w)/M =
        5*(x/M)+5*c^2+5*(y/M)+5*(z/M)+5*(w/M) := by field_simp
    rw [hform] at hdiv
    change _/M ≤ _ at hsmall hlinear hquad hcubic
    norm_num at hcubic hquad ⊢
    linarith only [hdiv,hsmall,hlinear,hquad,hcubic,hc2,hε]
  have hidentity : (∑ π : Equiv.Perm (Fin (n-3)), (X π+Y π)^2)/M =
      (∑ π, X π^2)/M+(∑ π, Y π^2)/M+2*((∑ π, X π*Y π)/M) := by
    have hpoint (x y : ℝ) : (x+y)^2=x^2+y^2+2*(x*y) := by ring
    simp only [hpoint,sum_add_distrib,← mul_sum]
    ring
  change (∑ π, X π^2)/M+(∑ π, Y π^2)/M ≤ _
  have hX : 0 ≤ (∑ π : Equiv.Perm (Fin (n-3)), X π^2)/M := by positivity
  norm_num at hEY ⊢
  linarith only [hEY,hidentity,hyoung,hUbound,hX,hε]


/-- For `F` `ε`-pseudo-random with a layered normalized representation of degree 5 and
`2^95 < n`, the analytic influence `I^A_{R,V}` with `|R| = |V| = 3` is at most `2^100 ε`. Each layer
is bounded through `exists_coefficient_prefix_energy_le` by conditional second moments on fibers
of at most three pairs. -/
theorem permAnalyticInfluence_quintic_three_prefix_le {n : ℕ} (hn : 2^95 < n)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ j, CoefficientArray j n)
    (hrep : IsLayeredNormalizedRepresentation 5 F a)
    {ε : ℝ} (hpr : IsPseudoRandomPerm 5 ε F) (R V : OrderedTuple 3 n) :
    permAnalyticInfluence 5 a R V ≤ (2 : ℝ)^100*ε := by
  classical
  have hlarge : 32 ≤ n := by norm_num at hn; omega
  have hfour : 4*5 ≤ n-1 := by omega
  let R0 : OrderedTuple 0 n := ⟨Fin.elim0,by intro i; exact Fin.elim0 i⟩
  have hε : 0 ≤ ε := by
    have h := permCondSq_le_of_pseudoRandomPerm (by decide : 0 ≤ 5) (by omega : 5 ≤ n) hpr R0 R0
    exact (by unfold permCondSq; positivity : 0 ≤ permCondSq F R0 R0).trans h
  have henergy (k : ℕ) (hk : 3 ≤ k) (hkd : k ≤ 5) (u : ℕ) (hu : u ≤ 3)
      (P Q : OrderedTuple u n) : permCondSq (coefficientRepresentation (a k)) P Q ≤ (2 : ℝ)^55*ε := by
    by_cases hk3 : k=3
    · subst k
      have h := original_cubic_layer_prefix_le (by decide : 5 ≤ 5) hn
        (by omega : u ≤ 5) F a hrep hpr P Q
      norm_num at h ⊢
      linarith only [h,hε]
    · by_cases hu1 : u ≤ 1
      · have h := original_layer_singleton_prefix_le (by decide : 1 ≤ 5) hfour hkd hu1 F a hrep hpr P Q
        norm_num
        linarith only [h,hε]
      · by_cases hu2 : u=2
        · subst u
          have h := original_quartic_higher_two_prefix_le (by decide : 4 ≤ 5) hn F a hrep hpr P Q
          simp only [show (5 : ℕ)-4=1 by decide,sum_range_one] at h
          have h4 : 0 ≤ permCondSq (coefficientRepresentation (a 4)) P Q := by unfold permCondSq; positivity
          have h5 : 0 ≤ permCondSq (coefficientRepresentation (a 5)) P Q := by unfold permCondSq; positivity
          have hk4 : 4 ≤ k := by omega
          interval_cases k <;> norm_num at h ⊢ <;> linarith only [h,h4,h5,hε]
        · have hu3 : u=3 := by omega
          subst u
          have h := original_quartic_quintic_three_prefix_le hn F a hrep hpr P Q
          have h4 : 0 ≤ permCondSq (coefficientRepresentation (a 4)) P Q := by unfold permCondSq; positivity
          have h5 : 0 ≤ permCondSq (coefficientRepresentation (a 5)) P Q := by unfold permCondSq; positivity
          have hk4 : 4 ≤ k := by omega
          interval_cases k <;> linarith only [h,h4,h5]
  have hterm (k : ℕ) (hk : k ∈ range 6) :
      (if h : 3 ≤ k then permAnalyticInfluenceLayer h (a k) R V else 0) ≤
        115200*((2 : ℝ)^55*ε) := by
    have hkd : k ≤ 5 := by have h := mem_range.mp hk; omega
    by_cases hk2 : 3 ≤ k
    · rw [dite_eq_left hk2]
      have hnk : 2^(19*k) < n :=
        (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left 19 hkd)).trans_lt hn
      obtain ⟨u,hu,P,Q,hsize,hbound⟩ := exists_coefficient_prefix_energy_le hk2 (by omega : 1 ≤ k)
        hnk (a k) (hrep.1 k) R V
      have hsum : (∑ σ : Equiv.Perm (Fin k), permCondSq (coefficientRepresentation (a k)) (P σ) (Q σ)) ≤
          (Nat.factorial k : ℝ)*((2 : ℝ)^55*ε) := by
        have h := sum_le_sum (fun σ (hσ : σ ∈ (univ : Finset (Equiv.Perm (Fin k)))) =>
          henergy k hk2 hkd (u σ) (hu σ) (P σ) (Q σ))
        simpa only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_perm,Fintype.card_fin] using h
      have hfac : (Nat.factorial k : ℝ) ≤ 120 := by exact_mod_cast (Nat.factorial_le hkd)
      calc
        _ ≤ 8*(Nat.factorial k : ℝ)*∑ σ : Equiv.Perm (Fin k),
            permCondSq (coefficientRepresentation (a k)) (P σ) (Q σ) := hbound
        _ ≤ 8*(Nat.factorial k : ℝ)*((Nat.factorial k : ℝ)*((2 : ℝ)^55*ε)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
        _ ≤ 8*120*(120*((2 : ℝ)^55*ε)) := by gcongr
        _ = _ := by ring
    · rw [dite_eq_right hk2]
      positivity
  unfold permAnalyticInfluence
  calc
    _ ≤ ∑ k ∈ range 6, 115200*((2 : ℝ)^55*ε) := sum_le_sum hterm
    _ = (6*115200*(2 : ℝ)^55)*ε := by simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) hε

end
end Slice.SymmetricGroup
