import Slice.SymmetricGroup.Gram.CubicPrefix
import Slice.SymmetricGroup.Gram.CubicGlobal
import Slice.SymmetricGroup.Gram.CubicFull
import Slice.SymmetricGroup.Gram.CubicGeneral

/-!
# Pseudo-randomness implies analytic globalness at degree four

Let `F : S_n → ℝ` be `ε`-pseudo-random (Definition 2.8 of Braverman–Khot–Minzer, *On Rich 2-to-1
Games*) with a layered normalized representation `a` of degree 4, and `2^76 < n`. For prefix
pairs `(R, V)` of size `2`, `3` and `4`, this file bounds the analytic influence
`I^A_{R,V}` of `a` by `2^64 ε`; these are the degree-four cases of
`exists_analyticallyGlobal_of_pseudoRandom_large` (Remark 6.7 of Filmus–Kindler–Lifshitz–Minzer,
*Hypercontractivity on the symmetric group*).

Each case first bounds the conditional second moments of the layers `a 3` and `a 4` on the fiber
`π(R) = V`. The restricted cubic and quartic need not be orthogonal. At two pairs the bound comes
from `original_cubic_higher_two_prefix_le`. At three and four pairs the restricted cubic is bounded
by its squared conditional mean plus an energy term (`cubic_restriction_secondMoment_le`), and the
quartic through the conditional moment of `a 3 + a 4`. The influence is then bounded by these
conditional moments through `exists_coefficient_prefix_energy_le`.
-/

namespace Slice.SymmetricGroup
open Finset
open scoped BigOperators
noncomputable section

lemma quartic_sq_sub_le (x y : ℝ) : (x - y)^2 ≤ 2*x^2+2*y^2 := by
  nlinarith only [sq_nonneg (x+y)]

/-- At degree four (with `2^76 < n`), on every two-pair fiber `π(R) = V` the conditional second
moments of `a 3` and `a 4` add up to at most `2^22 ε`. This is the case `d = 4` of
`original_cubic_higher_two_prefix_le`. -/
theorem original_cubic_quartic_two_prefix_le {n : ℕ} (hn : 2^76 < n)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ j, CoefficientArray j n)
    (hrep : IsLayeredNormalizedRepresentation 4 F a)
    {ε : ℝ} (hpr : IsPseudoRandomPerm 4 ε F) (R V : OrderedTuple 2 n) :
    permCondSq (coefficientRepresentation (a 3)) R V+
      permCondSq (coefficientRepresentation (a 4)) R V ≤ (2 : ℝ)^22*ε := by
  simpa only [show (4 : ℕ)-3=1 by decide,sum_range_one,zero_add]
    using original_cubic_higher_two_prefix_le (by decide : 3 ≤ 4) hn F a hrep hpr R V

/-- For `F` `ε`-pseudo-random with a layered normalized representation of degree 4 and `2^76 < n`,
the analytic influence `I^A_{R,V}` with `|R| = |V| = 2` is at most `2^64 ε`. -/
theorem permAnalyticInfluence_quartic_two_prefix_le {n : ℕ} (hn : 2^76 < n)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ j, CoefficientArray j n)
    (hrep : IsLayeredNormalizedRepresentation 4 F a)
    {ε : ℝ} (hpr : IsPseudoRandomPerm 4 ε F) (R V : OrderedTuple 2 n) :
    permAnalyticInfluence 4 a R V ≤ (2 : ℝ)^64*ε := by
  classical
  have hlarge : 32 ≤ n := by norm_num at hn; omega
  have hfour : 4*4 ≤ n-1 := by omega
  let R0 : OrderedTuple 0 n := ⟨Fin.elim0,by intro i; exact Fin.elim0 i⟩
  have hε : 0 ≤ ε := by
    have h := permCondSq_le_of_pseudoRandomPerm (by decide : 0 ≤ 4) (by omega : 4 ≤ n) hpr R0 R0
    exact (by unfold permCondSq; positivity : 0 ≤ permCondSq F R0 R0).trans h
  have henergy (k : ℕ) (hk : 2 ≤ k) (hkd : k ≤ 4) (u : ℕ) (hu : u ≤ 2)
      (P Q : OrderedTuple u n) : permCondSq (coefficientRepresentation (a k)) P Q ≤ (2 : ℝ)^22*ε := by
    by_cases hu1 : u ≤ 1
    · have h := original_layer_singleton_prefix_le (by decide : 1 ≤ 4) hfour hkd hu1 F a hrep hpr P Q
      norm_num
      linarith only [h,hε]
    · have hu2 : u=2 := by omega
      subst u
      by_cases hk2 : k=2
      · subst k
        have h := original_quadratic_two_prefix_le (by decide : 2 ≤ 4) hn F a hrep hpr P Q
        norm_num
        linarith only [h,hε]
      · have h := original_cubic_quartic_two_prefix_le hn F a hrep hpr P Q
        have hk3 : 3 ≤ k := by omega
        have h3 : 0 ≤ permCondSq (coefficientRepresentation (a 3)) P Q := by unfold permCondSq; positivity
        have h4 : 0 ≤ permCondSq (coefficientRepresentation (a 4)) P Q := by unfold permCondSq; positivity
        interval_cases k <;> linarith only [h,h3,h4]
  have hterm (k : ℕ) (hk : k ∈ range 5) :
      (if h : 2 ≤ k then permAnalyticInfluenceLayer h (a k) R V else 0) ≤
        4608*((2 : ℝ)^22*ε) := by
    have hkd : k ≤ 4 := by have h := mem_range.mp hk; omega
    by_cases hk2 : 2 ≤ k
    · rw [dite_eq_left hk2]
      have hnk : 2^(19*k) < n :=
        (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left 19 hkd)).trans_lt hn
      obtain ⟨u,hu,P,Q,hsize,hbound⟩ := exists_coefficient_prefix_energy_le hk2 (by omega : 1 ≤ k)
        hnk (a k) (hrep.1 k) R V
      have hsum : (∑ σ : Equiv.Perm (Fin k), permCondSq (coefficientRepresentation (a k)) (P σ) (Q σ)) ≤
          (Nat.factorial k : ℝ)*((2 : ℝ)^22*ε) := by
        have h := sum_le_sum (fun σ (hσ : σ ∈ (univ : Finset (Equiv.Perm (Fin k)))) =>
          henergy k hk2 hkd (u σ) (hu σ) (P σ) (Q σ))
        simpa only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_perm,Fintype.card_fin] using h
      have hfac : (Nat.factorial k : ℝ) ≤ 24 := by exact_mod_cast (Nat.factorial_le hkd)
      calc
        _ ≤ 8*(Nat.factorial k : ℝ)*∑ σ : Equiv.Perm (Fin k),
            permCondSq (coefficientRepresentation (a k)) (P σ) (Q σ) := hbound
        _ ≤ 8*(Nat.factorial k : ℝ)*((Nat.factorial k : ℝ)*((2 : ℝ)^22*ε)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
        _ ≤ 8*24*(24*((2 : ℝ)^22*ε)) := by gcongr
        _ = _ := by ring
    · rw [dite_eq_right hk2]
      positivity
  unfold permAnalyticInfluence
  calc
    _ ≤ ∑ k ∈ range 5, 4608*((2 : ℝ)^22*ε) := sum_le_sum hterm
    _ = (5*4608*(2 : ℝ)^22)*ε := by simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) hε


/-- At degree four (with `2^76 < n`), on every three-pair fiber `π(R) = V` the conditional second
moments of `a 3` and `a 4` add up to at most `2^42 ε`. The cubic is bounded by
`cubic_restriction_secondMoment_le` together with `original_cubic_three_prefix_mean_sq_le` for its
conditional mean, and the quartic by `(a 4)² ≤ 2 (a 3 + a 4)² + 2 (a 3)²` with
`original_cubic_quartic_three_prefix_sum_sq_le`. -/
theorem original_cubic_quartic_three_prefix_le {n : ℕ} (hn : 2^76 < n)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ j, CoefficientArray j n)
    (hrep : IsLayeredNormalizedRepresentation 4 F a)
    {ε : ℝ} (hpr : IsPseudoRandomPerm 4 ε F) (R V : OrderedTuple 3 n) :
    permCondSq (coefficientRepresentation (a 3)) R V+
      permCondSq (coefficientRepresentation (a 4)) R V ≤ (2 : ℝ)^42*ε := by
  classical
  have hlarge : 100000000 ≤ n := by norm_num at hn; omega
  have hfour : 4*4 ≤ n-1 := by omega
  let R0 : OrderedTuple 0 n := ⟨Fin.elim0,by intro i; exact Fin.elim0 i⟩
  let N : ℝ := Fintype.card (Equiv.Perm (Fin n))
  let M : ℝ := Fintype.card (Equiv.Perm (Fin (n-3)))
  have hN : 0 < N := by dsimp [N]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hglobal : (∑ π : Equiv.Perm (Fin n), F π^2)/N ≤ ε := by
    simpa [permCondSq,N] using permCondSq_le_of_pseudoRandomPerm (by decide : 0 ≤ 4) (by omega : 4 ≤ n) hpr R0 R0
  have hε : 0 ≤ ε := (by positivity : 0 ≤ (∑ π : Equiv.Perm (Fin n), F π^2)/N).trans hglobal
  let E3 : ℝ := (∑ π : Equiv.Perm (Fin n), coefficientRepresentation (a 3) π^2)/N
  have hE3 : E3 ≤ ε :=
    (div_le_div_of_nonneg_right (layer_secondMoment_le (by decide : 3 ≤ 4) F a hrep) hN.le).trans hglobal
  have hE3nonneg : 0 ≤ E3 := by dsimp [E3]; positivity
  have hI1 (P Q : OrderedTuple 1 n) : permAnalyticInfluenceLayer (by decide : 1 ≤ 3) (a 3) P Q ≤ 5184*ε := by
    obtain ⟨u,hu,P',Q',hsize,hbound⟩ := exists_coefficient_prefix_energy_le
      (by decide : 1 ≤ 3) (by decide : 1 ≤ 3)
      (by norm_num at hn ⊢; omega : 2^(19*3) < n) (a 3) (hrep.1 3) P Q
    have hsum := sum_le_sum (fun σ (hσ : σ ∈ (univ : Finset (Equiv.Perm (Fin 3)))) =>
      original_layer_singleton_prefix_le (by decide : 1 ≤ 4) hfour (by decide : 3 ≤ 4) (hu σ) F a hrep hpr (P' σ) (Q' σ))
    simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_perm,Fintype.card_fin] at hsum
    norm_num at hsum hbound
    linarith only [hbound,hsum]
  have hsmallCubicTwo : IsPseudoRandomPerm 2 ((2 : ℝ)^22*ε) (coefficientRepresentation (a 3)) := by
    intro P Q
    have h := original_cubic_quartic_two_prefix_le hn F a hrep hpr P Q
    have h4 : 0 ≤ permCondSq (coefficientRepresentation (a 4)) P Q := by unfold permCondSq; positivity
    linarith only [h,h4]
  have hI2 (P Q : OrderedTuple 2 n) : permAnalyticInfluenceLayer (by decide : 2 ≤ 3) (a 3) P Q ≤
      288*((2 : ℝ)^22*ε) := by
    obtain ⟨u,hu,P',Q',hsize,hbound⟩ := exists_coefficient_prefix_energy_le
      (by decide : 2 ≤ 3) (by decide : 1 ≤ 3)
      (by norm_num at hn ⊢; omega : 2^(19*3) < n) (a 3) (hrep.1 3) P Q
    have hsum := sum_le_sum (fun σ (hσ : σ ∈ (univ : Finset (Equiv.Perm (Fin 3)))) =>
      permCondSq_le_of_pseudoRandomPerm (hu σ) (by omega : 2 ≤ n) hsmallCubicTwo (P' σ) (Q' σ))
    simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_perm,Fintype.card_fin] at hsum
    norm_num at hsum hbound ⊢
    linarith only [hbound,hsum]
  have hI1sum : (∑ i : Fin 3, permAnalyticInfluenceLayer (by decide : 1 ≤ 3) (a 3)
      (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i))) ≤ 15552*ε := by
    have h := sum_le_sum (fun i (hi : i ∈ (univ : Finset (Fin 3))) =>
      hI1 (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i)))
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,show (3 : ℝ)*(5184*ε)=15552*ε by ring] using h
  have hI2sum : (∑ P : OrderedTuple 2 3, permAnalyticInfluenceLayer (by decide : 2 ≤ 3) (a 3)
      ⟨fun q => R.val (P.val q),R.property.comp P.property⟩
      ⟨fun q => V.val (P.val q),V.property.comp P.property⟩) ≤ 6*(288*((2 : ℝ)^22*ε)) := by
    have h := sum_le_sum (fun P (hP : P ∈ (univ : Finset (OrderedTuple 2 3))) =>
      hI2 ⟨fun q => R.val (P.val q),R.property.comp P.property⟩ ⟨fun q => V.val (P.val q),V.property.comp P.property⟩)
    simpa only [sum_const,card_univ,nsmul_eq_mul,show Fintype.card (OrderedTuple 2 3)=6 by decide,Nat.cast_ofNat] using h
  let J : Equiv.Perm (Fin (n-3)) → ℝ := fun π =>
    coefficientRepresentation (a 3) (prefixExtendPermutation R V π)+
      coefficientRepresentation (a 4) (prefixExtendPermutation R V π)
  have hJsq := original_cubic_quartic_three_prefix_sum_sq_le hn F a hrep hpr R V
  change (∑ π : Equiv.Perm (Fin (n-3)), J π^2)/M ≤ _ at hJsq
  have hmeansq := original_cubic_three_prefix_mean_sq_le (by decide : 3 ≤ 4) hn F a hrep hpr R V
  rw [permConditionalMeanArray_eq_prefix_mean] at hmeansq
  have hfrac : 4194304*(3 : ℝ)^2/((n-3 : ℕ) : ℝ) ≤ 1 := by
    apply (div_le_iff₀ (by exact_mod_cast (show 0 < n-3 by omega))).mpr
    norm_num
    exact_mod_cast (show 37748736 ≤ n-3 by omega)
  have hfactor : (32768*(3 : ℝ)^2+4194304*(3 : ℝ)^2/((n-3 : ℕ) : ℝ)+384+9216*(3 : ℝ)^3)*E3 ≤ 544129*ε := by
    calc
      _ ≤ (32768*9+1+384+9216*27)*E3 := mul_le_mul_of_nonneg_right (by nlinarith only [hfrac]) hE3nonneg
      _ ≤ 544129*ε := by linarith only [hE3]
  have hfull := cubic_restriction_secondMoment_le (by omega : 12 ≤ n-3) (by omega : n ≤ 2*(n-3-1)) (a 3) (hrep.1 3) R V
  change _ ≤ ((∑ π, coefficientRepresentation (a 3) (prefixExtendPermutation R V π))/M)^2+
    3*((32768*(3 : ℝ)^2+4194304*(3 : ℝ)^2/((n-3 : ℕ) : ℝ)+384+9216*(3 : ℝ)^3)*E3+
      8*(3 : ℝ)*_+((3 : ℝ)^2/2)*_) at hfull
  have h3full : permCondSq (coefficientRepresentation (a 3)) R V ≤ (2 : ℝ)^40*ε := by
    norm_num at hmeansq hI2sum ⊢
    linarith only [hfull,hmeansq,hfactor,hI1sum,hI2sum,hε]
  have hY (π : Equiv.Perm (Fin (n-3))) : coefficientRepresentation (a 4) (prefixExtendPermutation R V π)^2 ≤
      2*J π^2+2*coefficientRepresentation (a 3) (prefixExtendPermutation R V π)^2 := by
    have hy : coefficientRepresentation (a 4) (prefixExtendPermutation R V π)=
        J π-coefficientRepresentation (a 3) (prefixExtendPermutation R V π) := by dsimp only [J]; ring
    rw [hy]
    exact quartic_sq_sub_le _ _
  have hsumY := sum_le_sum (fun π (hπ : π ∈ (univ : Finset (Equiv.Perm (Fin (n-3))))) => hY π)
  simp only [sum_add_distrib,← mul_sum] at hsumY
  have hdivY := div_le_div_of_nonneg_right hsumY hM.le
  simp only [add_div,mul_div_assoc] at hdivY
  simp only [permCondSq_eq_prefix_complement_mean] at h3full ⊢
  change _/M ≤ _ at h3full
  change _/M+_/M ≤ _
  norm_num at hJsq h3full ⊢
  linarith only [hdivY,hJsq,h3full,hε]

/-- For `F` `ε`-pseudo-random with a layered normalized representation of degree 4 and `2^76 < n`,
the analytic influence `I^A_{R,V}` with `|R| = |V| = 3` is at most `2^64 ε`. -/
theorem permAnalyticInfluence_quartic_three_prefix_le {n : ℕ} (hn : 2^76 < n)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ j, CoefficientArray j n)
    (hrep : IsLayeredNormalizedRepresentation 4 F a)
    {ε : ℝ} (hpr : IsPseudoRandomPerm 4 ε F) (R V : OrderedTuple 3 n) :
    permAnalyticInfluence 4 a R V ≤ (2 : ℝ)^64*ε := by
  classical
  have hlarge : 32 ≤ n := by norm_num at hn; omega
  let R0 : OrderedTuple 0 n := ⟨Fin.elim0,by intro i; exact Fin.elim0 i⟩
  have hε : 0 ≤ ε := by
    have h := permCondSq_le_of_pseudoRandomPerm (by decide : 0 ≤ 4) (by omega : 4 ≤ n) hpr R0 R0
    exact (by unfold permCondSq; positivity : 0 ≤ permCondSq F R0 R0).trans h
  have henergy (k : ℕ) (hk : 3 ≤ k) (hkd : k ≤ 4) (u : ℕ) (hu : u ≤ 3)
      (P Q : OrderedTuple u n) : permCondSq (coefficientRepresentation (a k)) P Q ≤ (2 : ℝ)^42*ε := by
    by_cases hu2 : u ≤ 2
    · have hpk : IsPseudoRandomPerm 2 ((2 : ℝ)^22*ε) (coefficientRepresentation (a k)) := by
        intro P Q
        have h := original_cubic_quartic_two_prefix_le hn F a hrep hpr P Q
        have h3 : 0 ≤ permCondSq (coefficientRepresentation (a 3)) P Q := by unfold permCondSq; positivity
        have h4 : 0 ≤ permCondSq (coefficientRepresentation (a 4)) P Q := by unfold permCondSq; positivity
        interval_cases k <;> linarith only [h,h3,h4]
      have h := permCondSq_le_of_pseudoRandomPerm hu2 (by omega : 2 ≤ n) hpk P Q
      norm_num at h ⊢
      linarith only [h,hε]
    · have hu3 : u=3 := by omega
      subst u
      have h := original_cubic_quartic_three_prefix_le hn F a hrep hpr P Q
      have h3 : 0 ≤ permCondSq (coefficientRepresentation (a 3)) P Q := by unfold permCondSq; positivity
      have h4 : 0 ≤ permCondSq (coefficientRepresentation (a 4)) P Q := by unfold permCondSq; positivity
      interval_cases k <;> linarith only [h,h3,h4]
  have hterm (k : ℕ) (hk : k ∈ range 5) :
      (if h : 3 ≤ k then permAnalyticInfluenceLayer h (a k) R V else 0) ≤
        4608*((2 : ℝ)^42*ε) := by
    have hkd : k ≤ 4 := by have h := mem_range.mp hk; omega
    by_cases hk2 : 3 ≤ k
    · rw [dite_eq_left hk2]
      have hnk : 2^(19*k) < n :=
        (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left 19 hkd)).trans_lt hn
      obtain ⟨u,hu,P,Q,hsize,hbound⟩ := exists_coefficient_prefix_energy_le hk2 (by omega : 1 ≤ k)
        hnk (a k) (hrep.1 k) R V
      have hsum : (∑ σ : Equiv.Perm (Fin k), permCondSq (coefficientRepresentation (a k)) (P σ) (Q σ)) ≤
          (Nat.factorial k : ℝ)*((2 : ℝ)^42*ε) := by
        have h := sum_le_sum (fun σ (hσ : σ ∈ (univ : Finset (Equiv.Perm (Fin k)))) =>
          henergy k hk2 hkd (u σ) (hu σ) (P σ) (Q σ))
        simpa only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_perm,Fintype.card_fin] using h
      have hfac : (Nat.factorial k : ℝ) ≤ 24 := by exact_mod_cast (Nat.factorial_le hkd)
      calc
        _ ≤ 8*(Nat.factorial k : ℝ)*∑ σ : Equiv.Perm (Fin k),
            permCondSq (coefficientRepresentation (a k)) (P σ) (Q σ) := hbound
        _ ≤ 8*(Nat.factorial k : ℝ)*((Nat.factorial k : ℝ)*((2 : ℝ)^42*ε)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
        _ ≤ 8*24*(24*((2 : ℝ)^42*ε)) := by gcongr
        _ = _ := by ring
    · rw [dite_eq_right hk2]
      positivity
  unfold permAnalyticInfluence
  calc
    _ ≤ ∑ k ∈ range 5, 4608*((2 : ℝ)^42*ε) := sum_le_sum hterm
    _ = (5*4608*(2 : ℝ)^42)*ε := by simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) hε

/-- At degree four (with `2^76 < n`), on every four-pair fiber `π(R) = V` the conditional second
moments of `a 3` and `a 4` add up to at most `2^47 ε`. As in
`original_cubic_quartic_three_prefix_le`, with the conditional mean of the cubic bounded by
`original_cubic_four_prefix_mean_sq_le` and `a 3 + a 4` bounded as `F` minus its layers of degree
at most two. -/
theorem original_cubic_quartic_four_prefix_le {n : ℕ} (hn : 2^76 < n)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ j, CoefficientArray j n)
    (hrep : IsLayeredNormalizedRepresentation 4 F a)
    {ε : ℝ} (hpr : IsPseudoRandomPerm 4 ε F) (R V : OrderedTuple 4 n) :
    permCondSq (coefficientRepresentation (a 3)) R V+
      permCondSq (coefficientRepresentation (a 4)) R V ≤ (2 : ℝ)^47*ε := by
  classical
  have hlarge : 100000000 ≤ n := by norm_num at hn; omega
  have hfour : 4*4 ≤ n-1 := by omega
  let R0 : OrderedTuple 0 n := ⟨Fin.elim0,by intro i; exact Fin.elim0 i⟩
  let N : ℝ := Fintype.card (Equiv.Perm (Fin n))
  let M : ℝ := Fintype.card (Equiv.Perm (Fin (n-4)))
  let c : ℝ := coefficientRepresentation (a 0) (Equiv.refl (Fin n))
  have hN : 0 < N := by dsimp [N]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hc (π : Equiv.Perm (Fin n)) : coefficientRepresentation (a 0) π=c := by
    simp [c,coefficientRepresentation,permMonomial]
  have hglobal : (∑ π : Equiv.Perm (Fin n), F π^2)/N ≤ ε := by
    simpa [permCondSq,N] using permCondSq_le_of_pseudoRandomPerm (by decide : 0 ≤ 4) (by omega : 4 ≤ n) hpr R0 R0
  have hε : 0 ≤ ε := (by positivity : 0 ≤ (∑ π : Equiv.Perm (Fin n), F π^2)/N).trans hglobal
  have hc2 : c^2 ≤ ε := by
    have h := div_le_div_of_nonneg_right (layer_secondMoment_le (by decide : 0 ≤ 4) F a hrep) hN.le
    simp only [hc,sum_const,card_univ,nsmul_eq_mul] at h
    change N*c^2/N ≤ _ at h
    rw [mul_div_cancel_left₀ _ hN.ne'] at h
    exact h.trans hglobal
  let E3 : ℝ := (∑ π : Equiv.Perm (Fin n), coefficientRepresentation (a 3) π^2)/N
  have hE3 : E3 ≤ ε :=
    (div_le_div_of_nonneg_right (layer_secondMoment_le (by decide : 3 ≤ 4) F a hrep) hN.le).trans hglobal
  have hE3nonneg : 0 ≤ E3 := by dsimp [E3]; positivity
  have hlinear := original_linear_layer_prefix_le (by decide : 1 ≤ 4) hfour (by decide : 4 ≤ 4)
    F a hrep hpr R V
  have hquadratic := original_quadratic_layer_prefix_le (by decide : 4 ≤ 4) hn (by decide : 4 ≤ 4)
    F a hrep hpr R V
  have hI1 (P Q : OrderedTuple 1 n) : permAnalyticInfluenceLayer (by decide : 1 ≤ 3) (a 3) P Q ≤ 5184*ε := by
    obtain ⟨u,hu,P',Q',hsize,hbound⟩ := exists_coefficient_prefix_energy_le
      (by decide : 1 ≤ 3) (by decide : 1 ≤ 3)
      (by norm_num at hn ⊢; omega : 2^(19*3) < n) (a 3) (hrep.1 3) P Q
    have hsum := sum_le_sum (fun σ (hσ : σ ∈ (univ : Finset (Equiv.Perm (Fin 3)))) =>
      original_layer_singleton_prefix_le (by decide : 1 ≤ 4) hfour (by decide : 3 ≤ 4) (hu σ) F a hrep hpr (P' σ) (Q' σ))
    simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_perm,Fintype.card_fin] at hsum
    norm_num at hsum hbound
    linarith only [hbound,hsum]
  have hsmallCubicTwo : IsPseudoRandomPerm 2 ((2 : ℝ)^22*ε) (coefficientRepresentation (a 3)) := by
    intro P Q
    have h := original_cubic_quartic_two_prefix_le hn F a hrep hpr P Q
    have h4 : 0 ≤ permCondSq (coefficientRepresentation (a 4)) P Q := by unfold permCondSq; positivity
    linarith only [h,h4]
  have hI2 (P Q : OrderedTuple 2 n) : permAnalyticInfluenceLayer (by decide : 2 ≤ 3) (a 3) P Q ≤
      288*((2 : ℝ)^22*ε) := by
    obtain ⟨u,hu,P',Q',hsize,hbound⟩ := exists_coefficient_prefix_energy_le
      (by decide : 2 ≤ 3) (by decide : 1 ≤ 3)
      (by norm_num at hn ⊢; omega : 2^(19*3) < n) (a 3) (hrep.1 3) P Q
    have hsum := sum_le_sum (fun σ (hσ : σ ∈ (univ : Finset (Equiv.Perm (Fin 3)))) =>
      permCondSq_le_of_pseudoRandomPerm (hu σ) (by omega : 2 ≤ n) hsmallCubicTwo (P' σ) (Q' σ))
    simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_perm,Fintype.card_fin] at hsum
    norm_num at hsum hbound ⊢
    linarith only [hbound,hsum]
  have hI1sum : (∑ i : Fin 4, permAnalyticInfluenceLayer (by decide : 1 ≤ 3) (a 3)
      (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i))) ≤ 20736*ε := by
    have h := sum_le_sum (fun i (hi : i ∈ (univ : Finset (Fin 4))) =>
      hI1 (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i)))
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,show (4 : ℝ)*(5184*ε)=20736*ε by ring] using h
  have hI2sum : (∑ P : OrderedTuple 2 4, permAnalyticInfluenceLayer (by decide : 2 ≤ 3) (a 3)
      ⟨fun q => R.val (P.val q),R.property.comp P.property⟩
      ⟨fun q => V.val (P.val q),V.property.comp P.property⟩) ≤ 12*(288*((2 : ℝ)^22*ε)) := by
    have h := sum_le_sum (fun P (hP : P ∈ (univ : Finset (OrderedTuple 2 4))) =>
      hI2 ⟨fun q => R.val (P.val q),R.property.comp P.property⟩ ⟨fun q => V.val (P.val q),V.property.comp P.property⟩)
    simpa only [sum_const,card_univ,nsmul_eq_mul,show Fintype.card (OrderedTuple 2 4)=12 by decide,Nat.cast_ofNat] using h
  have hF (π : Equiv.Perm (Fin n)) : F π=c+coefficientRepresentation (a 1) π+
      coefficientRepresentation (a 2) π+coefficientRepresentation (a 3) π+coefficientRepresentation (a 4) π := by
    have h := congrFun hrep.2 π
    simpa only [Finset.sum_apply,sum_range_succ,sum_range_zero,zero_add,hc] using h
  let J : Equiv.Perm (Fin (n-4)) → ℝ := fun π => F (prefixExtendPermutation R V π)-c-
    coefficientRepresentation (a 1) (prefixExtendPermutation R V π)-coefficientRepresentation (a 2) (prefixExtendPermutation R V π)
  have hpoint (π : Equiv.Perm (Fin (n-4))) : J π^2 ≤
      4*F (prefixExtendPermutation R V π)^2+4*c^2+
        4*coefficientRepresentation (a 1) (prefixExtendPermutation R V π)^2+
          4*coefficientRepresentation (a 2) (prefixExtendPermutation R V π)^2 := by
    dsimp only [J]
    nlinarith [sq_nonneg (F (prefixExtendPermutation R V π)+c),
      sq_nonneg (F (prefixExtendPermutation R V π)+coefficientRepresentation (a 1) (prefixExtendPermutation R V π)),
      sq_nonneg (F (prefixExtendPermutation R V π)+coefficientRepresentation (a 2) (prefixExtendPermutation R V π)),
      sq_nonneg (c-coefficientRepresentation (a 1) (prefixExtendPermutation R V π)),
      sq_nonneg (c-coefficientRepresentation (a 2) (prefixExtendPermutation R V π)),
      sq_nonneg (coefficientRepresentation (a 1) (prefixExtendPermutation R V π)-coefficientRepresentation (a 2) (prefixExtendPermutation R V π))]
  have hsum := sum_le_sum (fun π (hπ : π ∈ (univ : Finset (Equiv.Perm (Fin (n-4))))) => hpoint π)
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at hsum
  have hdiv := div_le_div_of_nonneg_right hsum hM.le
  have hsmall := permCondSq_le_of_pseudoRandomPerm (by decide : 4 ≤ 4) (by omega : 4 ≤ n) hpr R V
  rw [permCondSq_eq_prefix_complement_mean] at hsmall hlinear hquadratic
  have hJsq : (∑ π : Equiv.Perm (Fin (n-4)), J π^2)/M ≤ (2 : ℝ)^38*ε := by
    change _/M ≤ (4*(∑ π, F (prefixExtendPermutation R V π)^2)+4*(M*c^2)+
      4*(∑ π, coefficientRepresentation (a 1) (prefixExtendPermutation R V π)^2)+
      4*(∑ π, coefficientRepresentation (a 2) (prefixExtendPermutation R V π)^2))/M at hdiv
    have hform (x y z : ℝ) : (4*x+4*(M*c^2)+4*y+4*z)/M =
        4*(x/M)+4*c^2+4*(y/M)+4*(z/M) := by field_simp
    rw [hform] at hdiv
    change _/M ≤ _ at hsmall hlinear hquadratic
    norm_num
    linarith only [hdiv,hsmall,hlinear,hquadratic,hc2,hε]
  have hmeansq := original_cubic_four_prefix_mean_sq_le hn F a hrep hpr R V
  rw [permConditionalMeanArray_eq_prefix_mean] at hmeansq
  have hfrac : 4194304*(4 : ℝ)^2/((n-4 : ℕ) : ℝ) ≤ 1 := by
    apply (div_le_iff₀ (by exact_mod_cast (show 0 < n-4 by omega))).mpr
    norm_num
    exact_mod_cast (show 67108864 ≤ n-4 by omega)
  have hfactor : (32768*(4 : ℝ)^2+4194304*(4 : ℝ)^2/((n-4 : ℕ) : ℝ)+384+9216*(4 : ℝ)^3)*E3 ≤ 1114497*ε := by
    calc
      _ ≤ (32768*16+1+384+9216*64)*E3 := mul_le_mul_of_nonneg_right (by nlinarith only [hfrac]) hE3nonneg
      _ ≤ 1114497*ε := by linarith only [hE3]
  have hfull := cubic_restriction_secondMoment_le (by omega : 12 ≤ n-4) (by omega : n ≤ 2*(n-4-1)) (a 3) (hrep.1 3) R V
  change _ ≤ ((∑ π, coefficientRepresentation (a 3) (prefixExtendPermutation R V π))/M)^2+
    3*((32768*(4 : ℝ)^2+4194304*(4 : ℝ)^2/((n-4 : ℕ) : ℝ)+384+9216*(4 : ℝ)^3)*E3+
      8*(4 : ℝ)*_+((4 : ℝ)^2/2)*_) at hfull
  have h3full : permCondSq (coefficientRepresentation (a 3)) R V ≤ (2 : ℝ)^45*ε := by
    norm_num at hmeansq hI2sum ⊢
    linarith only [hfull,hmeansq,hfactor,hI1sum,hI2sum,hε]
  have hY (π : Equiv.Perm (Fin (n-4))) : coefficientRepresentation (a 4) (prefixExtendPermutation R V π)^2 ≤
      2*J π^2+2*coefficientRepresentation (a 3) (prefixExtendPermutation R V π)^2 := by
    have h := hF (prefixExtendPermutation R V π)
    have hy : coefficientRepresentation (a 4) (prefixExtendPermutation R V π)=
        J π-coefficientRepresentation (a 3) (prefixExtendPermutation R V π) := by dsimp only [J]; linarith only [h]
    rw [hy]
    exact quartic_sq_sub_le _ _
  have hsumY := sum_le_sum (fun π (hπ : π ∈ (univ : Finset (Equiv.Perm (Fin (n-4))))) => hY π)
  simp only [sum_add_distrib,← mul_sum] at hsumY
  have hdivY := div_le_div_of_nonneg_right hsumY hM.le
  simp only [add_div,mul_div_assoc] at hdivY
  simp only [permCondSq_eq_prefix_complement_mean] at h3full ⊢
  change _/M ≤ _ at h3full
  change _/M+_/M ≤ _
  norm_num at hJsq h3full ⊢
  linarith only [hdivY,hJsq,h3full,hε]

/-- For `F` `ε`-pseudo-random with a layered normalized representation of degree 4 and `2^76 < n`,
the analytic influence `I^A_{R,V}` with `|R| = |V| = 4` is at most `2^64 ε`. -/
theorem permAnalyticInfluence_quartic_four_prefix_le {n : ℕ} (hn : 2^76 < n)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ j, CoefficientArray j n)
    (hrep : IsLayeredNormalizedRepresentation 4 F a)
    {ε : ℝ} (hpr : IsPseudoRandomPerm 4 ε F) (R V : OrderedTuple 4 n) :
    permAnalyticInfluence 4 a R V ≤ (2 : ℝ)^64*ε := by
  classical
  have hlarge : 32 ≤ n := by norm_num at hn; omega
  let R0 : OrderedTuple 0 n := ⟨Fin.elim0,by intro i; exact Fin.elim0 i⟩
  have hε : 0 ≤ ε := by
    have h := permCondSq_le_of_pseudoRandomPerm (by decide : 0 ≤ 4) (by omega : 4 ≤ n) hpr R0 R0
    exact (by unfold permCondSq; positivity : 0 ≤ permCondSq F R0 R0).trans h
  have henergy (u : ℕ) (hu : u ≤ 4) (P Q : OrderedTuple u n) :
      permCondSq (coefficientRepresentation (a 4)) P Q ≤ (2 : ℝ)^47*ε := by
    by_cases hu3 : u ≤ 3
    · have hpk : IsPseudoRandomPerm 3 ((2 : ℝ)^42*ε) (coefficientRepresentation (a 4)) := by
        intro P Q
        have h := original_cubic_quartic_three_prefix_le hn F a hrep hpr P Q
        have h3 : 0 ≤ permCondSq (coefficientRepresentation (a 3)) P Q := by unfold permCondSq; positivity
        linarith only [h,h3]
      have h := permCondSq_le_of_pseudoRandomPerm hu3 (by omega : 3 ≤ n) hpk P Q
      norm_num at h ⊢
      linarith only [h,hε]
    · have hu4 : u=4 := by omega
      subst u
      have h := original_cubic_quartic_four_prefix_le hn F a hrep hpr P Q
      have h3 : 0 ≤ permCondSq (coefficientRepresentation (a 3)) P Q := by unfold permCondSq; positivity
      linarith only [h,h3]
  obtain ⟨u,hu,P,Q,hsize,hbound⟩ := exists_coefficient_prefix_energy_le (by decide : 4 ≤ 4)
    (by decide : 1 ≤ 4) (by convert hn using 1) (a 4) (hrep.1 4) R V
  have hsum := sum_le_sum (fun σ (hσ : σ ∈ (univ : Finset (Equiv.Perm (Fin 4)))) =>
    henergy (u σ) (hu σ) (P σ) (Q σ))
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_perm,Fintype.card_fin] at hsum
  norm_num at hsum hbound
  unfold permAnalyticInfluence
  simp only [sum_range_succ,sum_range_zero,zero_add,
    dite_eq_right (show ¬4 ≤ 0 by omega),dite_eq_right (show ¬4 ≤ 1 by omega),
    dite_eq_right (show ¬4 ≤ 2 by omega),dite_eq_right (show ¬4 ≤ 3 by omega),
    dite_eq_left (show 4 ≤ 4 by omega)]
  norm_num
  linarith only [hbound,hsum,hε]

end
end Slice.SymmetricGroup
