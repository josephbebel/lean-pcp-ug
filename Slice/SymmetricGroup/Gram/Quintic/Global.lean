import Slice.SymmetricGroup.Gram.Quintic.HighPart
import Slice.SymmetricGroup.Gram.Quartic.Global

/-!
# The degree-five layer at two pairs, and degree-six analytic influences at two pairs

Let `F : S_n → ℝ` be `ε`-pseudo-random (Definition 2.8 of Braverman–Khot–Minzer, *On Rich 2-to-1
Games*) with a layered normalized representation `a` of degree `d ≥ 5`, and `2^(19d) < n`. On a
two-pair fiber `π(R) = V`, `original_quintic_higher_two_prefix_le` bounds by `2^33 ε` the
conditional second moments of the degree-5 layer and of the sum of all layers of degree `≥ 6`. In
the cross term, the restricted quintic is split by `exists_quintic_restriction_high_part_le` into a
part of degree at most three, which is orthogonal to the restricted higher layers, and a part of
small energy, which Young's inequality absorbs.

For degree six, `permAnalyticInfluence_sextic_two_prefix_le` then bounds the analytic influence
`I^A_{R,V}` with `|R| = 2` by `2^144 ε`, one case of
`exists_analyticallyGlobal_of_pseudoRandom_large` (Remark 6.7 of Filmus–Kindler–Lifshitz–Minzer,
*Hypercontractivity on the symmetric group*).
-/

open Finset
open scoped BigOperators
noncomputable section
namespace Slice.SymmetricGroup
open AnalyticContraction

/-- For `d ≥ 5` and `2^(19d) < n`, on every two-pair fiber `π(R) = V` the conditional second
moments of the degree-5 layer and of the sum of the layers of degree `≥ 6` add up to at most
`2^33 ε`. -/
theorem original_quintic_higher_two_prefix_le {d n : ℕ} (hd : 5 ≤ d) (hn : 2^(19*d) < n)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ j, CoefficientArray j n)
    (hrep : IsLayeredNormalizedRepresentation d F a)
    {ε : ℝ} (hpr : IsPseudoRandomPerm d ε F) (R V : OrderedTuple 2 n) :
    permCondSq (coefficientRepresentation (a 5)) R V+
      permCondSq (fun π => ∑ j ∈ range (d-5), coefficientRepresentation (a (j+6)) π) R V ≤ (2 : ℝ)^33*ε := by
  classical
  have hn5 : 2^95 < n := (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left 19 hd)).trans_lt hn
  have hlarge : 147573952589676412930 ≤ n := by norm_num at hn5; omega
  have hfour : 4*d ≤ n-1 := by
    calc
      _ ≤ 4*2^d := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
      _ = 2^(d+2) := by ring
      _ ≤ 2^(19*d) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ n-1 := by omega
  let R0 : OrderedTuple 0 n := ⟨Fin.elim0,by intro i; exact Fin.elim0 i⟩
  let N : ℝ := Fintype.card (Equiv.Perm (Fin n))
  let M : ℝ := Fintype.card (Equiv.Perm (Fin (n-2)))
  let E : ℝ := (∑ π : Equiv.Perm (Fin n), coefficientRepresentation (a 5) π^2)/N
  have hN : 0 < N := by dsimp only [N]; positivity
  have hM : 0 < M := by dsimp only [M]; positivity
  have hE : 0 ≤ E := by dsimp only [E]; positivity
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
  have hIsum : (∑ i : Fin 2, permAnalyticInfluenceLayer (by decide : 1 ≤ 5) (a 5)
      (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i))) ≤ 4147200*ε := by
    have hh := sum_le_sum (fun i (hi : i ∈ (univ : Finset (Fin 2))) =>
      hI (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i)))
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,
      show (2 : ℝ)*(2073600*ε)=4147200*ε by ring] using hh
  obtain ⟨U,G,hG,hpoint,hU⟩ := exists_quintic_restriction_high_part_le (by omega : 20 ≤ n-2)
    (by omega : 2 ≤ n-2) (a 5) (hrep.1 5) R V
  have hfrac : (2 : ℝ)^65*(2 : ℝ)^2/((n-2 : ℕ) : ℝ) ≤ 1 := by
    apply (div_le_iff₀ (by exact_mod_cast (show 0 < n-2 by omega))).mpr
    norm_num
    exact_mod_cast (show 147573952589676412928 ≤ n-2 by omega)
  have hfactor : ((2 : ℝ)^65*(2 : ℝ)^2/((n-2 : ℕ) : ℝ)+2^(2+1))*E ≤ 9*ε := by
    calc
      _ ≤ (1+2^(2+1))*E := mul_le_mul_of_nonneg_right (by linarith only [hfrac]) hE
      _ ≤ _ := by norm_num; linarith only [hE5]
  have hUbound : (∑ π : Equiv.Perm (Fin (n-2)), U π^2)/M ≤ (2 : ℝ)^30*ε := by
    change _/M ≤ 3*((((2 : ℝ)^65*(2 : ℝ)^2)/((n-2 : ℕ) : ℝ)+2^(2+1))*E+32*(2 : ℝ)*_) at hU
    norm_num at hU hfactor hIsum ⊢
    linarith only [hU,hfactor,hIsum,hε]
  let X : Equiv.Perm (Fin (n-2)) → ℝ := fun π => coefficientRepresentation (a 5) (prefixExtendPermutation R V π)
  let Y : Equiv.Perm (Fin (n-2)) → ℝ := fun π =>
    ∑ j ∈ range (d-5), coefficientRepresentation (a (j+6)) (prefixExtendPermutation R V π)
  have horth : (∑ π : Equiv.Perm (Fin (n-2)), G π*Y π)=0 := by
    simp only [Y,mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro j hj
    exact normalized_restriction_pairing_eq_zero (by omega : 2+3<j+6)
      (a (j+6)) (hrep.1 (j+6)) R V G hG
  have hpair : (∑ π : Equiv.Perm (Fin (n-2)), X π*Y π)=∑ π, U π*Y π := by
    simp only [X,hpoint,add_mul,sum_add_distrib]
    change (∑ π, U π*Y π)+(∑ π, G π*Y π)=_
    rw [horth,add_zero]
  have hyoung : -2*((∑ π : Equiv.Perm (Fin (n-2)), U π^2)/M)-
      (1/2)*((∑ π, Y π^2)/M) ≤ 2*((∑ π, X π*Y π)/M) := by
    have hh := sum_le_sum (fun π (hπ : π ∈ (univ : Finset (Equiv.Perm (Fin (n-2))))) =>
      show -2*U π^2-(1/2)*Y π^2 ≤ 2*(U π*Y π) by nlinarith [sq_nonneg (2*U π+Y π)])
    simp only [sum_sub_distrib,← mul_sum] at hh
    have hdiv := div_le_div_of_nonneg_right hh hM.le
    rw [hpair]
    convert hdiv using 1 <;> ring
  have hjoined := original_quartic_higher_two_prefix_le (by omega : 4 ≤ d) hn F a hrep hpr R V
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
  have hXY : (∑ π : Equiv.Perm (Fin (n-2)), (X π+Y π)^2)/M ≤ (2 : ℝ)^27*ε := by
    have hh : permCondSq (fun π => coefficientRepresentation (a 5) π+
        ∑ j ∈ range (d-5), coefficientRepresentation (a (j+6)) π) R V ≤ (2 : ℝ)^27*ε := by
      linarith only [hjoined,h4nonneg]
    rw [permCondSq_eq_prefix_complement_mean] at hh
    exact hh
  have hidentity : (∑ π : Equiv.Perm (Fin (n-2)), (X π+Y π)^2)/M =
      (∑ π, X π^2)/M+(∑ π, Y π^2)/M+2*((∑ π, X π*Y π)/M) := by
    have hp (x y : ℝ) : (x+y)^2=x^2+y^2+2*(x*y) := by ring
    simp only [hp,sum_add_distrib,← mul_sum]
    ring
  rw [permCondSq_eq_prefix_complement_mean,permCondSq_eq_prefix_complement_mean]
  change (∑ π, X π^2)/M+(∑ π, Y π^2)/M ≤ _
  have hX : 0 ≤ (∑ π : Equiv.Perm (Fin (n-2)), X π^2)/M := by positivity
  norm_num at hXY hUbound ⊢
  linarith only [hXY,hidentity,hyoung,hUbound,hX,hε]


/-- For `F` `ε`-pseudo-random with a layered normalized representation of degree 6 and
`2^114 < n`, the analytic influence `I^A_{R,V}` with `|R| = |V| = 2` is at most `2^144 ε`. Each
layer is bounded through `exists_coefficient_prefix_energy_le` by conditional second moments on
fibers of at most two pairs. -/
theorem permAnalyticInfluence_sextic_two_prefix_le {n : ℕ} (hn : 2^114 < n)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ j, CoefficientArray j n)
    (hrep : IsLayeredNormalizedRepresentation 6 F a)
    {ε : ℝ} (hpr : IsPseudoRandomPerm 6 ε F) (R V : OrderedTuple 2 n) :
    permAnalyticInfluence 6 a R V ≤ (2 : ℝ)^144*ε := by
  classical
  have hlarge : 32 ≤ n := by norm_num at hn; omega
  have hfour : 4*6 ≤ n-1 := by omega
  let R0 : OrderedTuple 0 n := ⟨Fin.elim0,by intro i; exact Fin.elim0 i⟩
  have hε : 0 ≤ ε := by
    have h := permCondSq_le_of_pseudoRandomPerm (by decide : 0 ≤ 6) (by omega : 6 ≤ n) hpr R0 R0
    exact (by unfold permCondSq; positivity : 0 ≤ permCondSq F R0 R0).trans h
  have henergy (k : ℕ) (hk : 2 ≤ k) (hkd : k ≤ 6) (u : ℕ) (hu : u ≤ 2)
      (P Q : OrderedTuple u n) : permCondSq (coefficientRepresentation (a k)) P Q ≤ (2 : ℝ)^33*ε := by
    by_cases hu1 : u ≤ 1
    · have h := original_layer_singleton_prefix_le (by decide : 1 ≤ 6) hfour hkd hu1 F a hrep hpr P Q
      norm_num
      linarith only [h,hε]
    · have hu2 : u=2 := by omega
      subst u
      by_cases hk2 : k=2
      · subst k
        have h := original_quadratic_two_prefix_le (by decide : 2 ≤ 6) hn F a hrep hpr P Q
        norm_num
        linarith only [h,hε]
      · by_cases hk3 : k=3
        · subst k
          have h := original_cubic_higher_two_prefix_le (by decide : 3 ≤ 6) hn F a hrep hpr P Q
          have htail : 0 ≤ permCondSq (fun π => ∑ j ∈ range (6-3), coefficientRepresentation (a (j+4)) π) P Q := by
            unfold permCondSq
            positivity
          norm_num at h ⊢
          linarith only [h,htail,hε]
        · by_cases hk4 : k=4
          · subst k
            have hh := original_quartic_higher_two_prefix_le (by decide : 4 ≤ 6) hn F a hrep hpr P Q
            have htail : 0 ≤ permCondSq (fun π => ∑ j ∈ range (6-4),
                coefficientRepresentation (a (j+5)) π) P Q := by
              unfold permCondSq
              positivity
            norm_num at hh ⊢
            linarith only [hh,htail,hε]
          · have hh := original_quintic_higher_two_prefix_le (by decide : 5 ≤ 6) hn F a hrep hpr P Q
            simp only [show (6 : ℕ)-5=1 by decide,sum_range_one] at hh
            have h5 : 0 ≤ permCondSq (coefficientRepresentation (a 5)) P Q := by unfold permCondSq; positivity
            have h6 : 0 ≤ permCondSq (coefficientRepresentation (a 6)) P Q := by unfold permCondSq; positivity
            have hk5 : 5 ≤ k := by omega
            interval_cases k <;> linarith only [hh,h5,h6]
  have hterm (k : ℕ) (hk : k ∈ range 7) :
      (if h : 2 ≤ k then permAnalyticInfluenceLayer h (a k) R V else 0) ≤
        4147200*((2 : ℝ)^33*ε) := by
    have hkd : k ≤ 6 := by have h := mem_range.mp hk; omega
    by_cases hk2 : 2 ≤ k
    · rw [dite_eq_left hk2]
      have hnk : 2^(19*k) < n :=
        (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left 19 hkd)).trans_lt hn
      obtain ⟨u,hu,P,Q,hsize,hbound⟩ := exists_coefficient_prefix_energy_le hk2 (by omega : 1 ≤ k)
        hnk (a k) (hrep.1 k) R V
      have hsum : (∑ σ : Equiv.Perm (Fin k), permCondSq (coefficientRepresentation (a k)) (P σ) (Q σ)) ≤
          (Nat.factorial k : ℝ)*((2 : ℝ)^33*ε) := by
        have h := sum_le_sum (fun σ (hσ : σ ∈ (univ : Finset (Equiv.Perm (Fin k)))) =>
          henergy k hk2 hkd (u σ) (hu σ) (P σ) (Q σ))
        simpa only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_perm,Fintype.card_fin] using h
      have hfac : (Nat.factorial k : ℝ) ≤ 720 := by exact_mod_cast (Nat.factorial_le hkd)
      calc
        _ ≤ 8*(Nat.factorial k : ℝ)*∑ σ : Equiv.Perm (Fin k),
            permCondSq (coefficientRepresentation (a k)) (P σ) (Q σ) := hbound
        _ ≤ 8*(Nat.factorial k : ℝ)*((Nat.factorial k : ℝ)*((2 : ℝ)^33*ε)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
        _ ≤ 8*720*(720*((2 : ℝ)^33*ε)) := by gcongr
        _ = _ := by ring
    · rw [dite_eq_right hk2]
      positivity
  unfold permAnalyticInfluence
  calc
    _ ≤ ∑ k ∈ range 7, 4147200*((2 : ℝ)^33*ε) := sum_le_sum hterm
    _ = (7*4147200*(2 : ℝ)^33)*ε := by simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) hε

end Slice.SymmetricGroup
