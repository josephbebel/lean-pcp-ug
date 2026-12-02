import Slice.SymmetricGroup.Gram.Quartic.HighOne
import Slice.SymmetricGroup.Gram.Quartic.Means

/-!
# Degree five at prefixes of size four

Let `F` be `ε`-pseudorandom at degree five, `n > 2^95`, with normalized layered representation
`a`, and fix a prefix pair of size four. The analytic influences of the quartic layer at the
sub-prefixes of sizes at most three are bounded by `exists_coefficient_prefix_energy_le` and the
bounds at smaller prefixes (`original_layer_singleton_prefix_le`,
`original_quartic_higher_two_prefix_le`, `original_quartic_quintic_three_prefix_le`). They control
the non-constant part `U` of the restricted quartic layer
(`exists_quartic_restriction_high_one_part_le`); the constant part is orthogonal to the restricted
quintic layer, so Young's inequality bounds the cross term, and the bound
`original_quartic_quintic_sum_prefix_le` on the sum then shows that the conditional second moments
of the quartic and quintic layers sum to at most `2^82 ε`
(`original_quartic_quintic_four_prefix_le`). The
analytic influence at a prefix of size four follows:
`permAnalyticInfluence 5 a R V ≤ 2^100 ε` (`permAnalyticInfluence_quintic_four_prefix_le`).
-/

namespace Slice.SymmetricGroup
open Finset AnalyticContraction
open scoped BigOperators
noncomputable section

lemma quartic_orderedTuple_card (k n : ℕ) :
    Fintype.card (OrderedTuple k n) = n.descFactorial k := by
  let e : OrderedTuple k n ≃ (Fin k ↪ Fin n) :=
    { toFun := fun P => ⟨P.val, P.property⟩
      invFun := fun P => ⟨P, P.injective⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_embedding_eq]
  simp

lemma quartic_cross_term_lower_bound (u y : ℝ) :
    -2*u^2-(1/2)*y^2 ≤ 2*(u*y) := by
  nlinarith only [sq_nonneg (2*u+y)]

lemma quartic_prefix_influence_sum_le {n t k : ℕ} (hk : k ≤ 4)
    (a : CoefficientArray 4 n) (R V : OrderedTuple t n) {C : ℝ}
    (h : ∀ P Q : OrderedTuple k n, permAnalyticInfluenceLayer hk a P Q ≤ C) :
    (∑ P : OrderedTuple k t, permAnalyticInfluenceLayer hk a
      ⟨fun i => R.val (P.val i), R.property.comp P.property⟩
      ⟨fun i => V.val (P.val i), V.property.comp P.property⟩) ≤
        (t.descFactorial k : ℝ) * C := by
  calc
    _ ≤ ∑ _P : OrderedTuple k t, C := Finset.sum_le_sum (fun _ _ => h _ _)
    _ = _ := by rw [sum_const, card_univ, quartic_orderedTuple_card, nsmul_eq_mul]

/-- If `F` is `ε`-pseudorandom at degree five, `n > 2^95`, with normalized layered representation
`a` of degree five, then at every prefix pair of size four the conditional second moments of the
quartic and quintic layers `f₄ = coefficientRepresentation (a 4)` and
`f₅ = coefficientRepresentation (a 5)` satisfy `permCondSq f₄ R V + permCondSq f₅ R V ≤ 2^82 ε`. -/
theorem original_quartic_quintic_four_prefix_le {n : ℕ} (hn : 2^95 < n)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ j, CoefficientArray j n)
    (hrep : IsLayeredNormalizedRepresentation 5 F a)
    {ε : ℝ} (hpr : IsPseudoRandomPerm 5 ε F) (R V : OrderedTuple 4 n) :
    permCondSq (coefficientRepresentation (a 4)) R V+
      permCondSq (coefficientRepresentation (a 5)) R V ≤ (2 : ℝ)^82*ε := by
  classical
  let d : ℕ := 5
  have hd : 4 ≤ d := by decide
  have hnd : 2^(19*d)<n := hn
  have hn4 : 2^76 < n := (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left 19 hd)).trans_lt hnd
  have hlarge : 2199023255556 ≤ n := by norm_num at hn4; norm_num at hn; omega
  have hfour : 4*d ≤ n-1 := by
    calc
      _ ≤ 4*2^d := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
      _ = 2^(d+2) := by ring
      _ ≤ 2^(19*d) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ n-1 := by omega
  let R0 : OrderedTuple 0 n := ⟨Fin.elim0,by intro i; exact Fin.elim0 i⟩
  let N : ℝ := Fintype.card (Equiv.Perm (Fin n))
  let M : ℝ := Fintype.card (Equiv.Perm (Fin (n-4)))
  have hN : 0 < N := by dsimp [N]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hglobal : (∑ π : Equiv.Perm (Fin n), F π^2)/N ≤ ε := by
    simpa [permCondSq,N] using permCondSq_le_of_pseudoRandomPerm (by omega : 0 ≤ d)
      (by omega : d ≤ n) hpr R0 R0
  have hε : 0 ≤ ε := (by positivity : 0 ≤ (∑ π : Equiv.Perm (Fin n), F π^2)/N).trans hglobal
  have hE4 : (∑ π : Equiv.Perm (Fin n), coefficientRepresentation (a 4) π^2)/N ≤ ε :=
    (div_le_div_of_nonneg_right (layer_secondMoment_le (by omega : 4 ≤ d) F a hrep) hN.le).trans hglobal
  have hI_small {j : ℕ} (hj : j ≤ 1) (P Q : OrderedTuple j n) :
      permAnalyticInfluenceLayer (by omega : j ≤ 4) (a 4) P Q ≤ 82944*ε := by
    obtain ⟨u,hu,P',Q',hsize,hbound⟩ := exists_coefficient_prefix_energy_le
      (by omega : j ≤ 4) (by decide : 1 ≤ 4) hn4 (a 4) (hrep.1 4) P Q
    have hsum := sum_le_sum (fun σ (hσ : σ ∈ (univ : Finset (Equiv.Perm (Fin 4)))) =>
      original_layer_singleton_prefix_le (by decide : 1 ≤ 5)
        (by dsimp [d] at hfour; exact hfour) (by decide : 4 ≤ 5)
        ((hu σ).trans hj) F a hrep hpr (P' σ) (Q' σ))
    simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_perm,Fintype.card_fin] at hsum
    norm_num at hsum hbound
    linarith only [hbound,hsum]
  have hIsum : (∑ i : Fin 4, permAnalyticInfluenceLayer (by decide : 1 ≤ 4) (a 4)
      (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i))) ≤ 331776*ε := by
    have h := sum_le_sum (fun i (hi : i ∈ (univ : Finset (Fin 4))) =>
      hI_small le_rfl (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i)))
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,show (4 : ℝ)*(82944*ε)=331776*ε by ring] using h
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
  have hI2sum : (∑ P : OrderedTuple 2 4, permAnalyticInfluenceLayer (by decide : 2 ≤ 4) (a 4)
      ⟨fun q => R.val (P.val q),R.property.comp P.property⟩
      ⟨fun q => V.val (P.val q),V.property.comp P.property⟩) ≤ 55296*((2 : ℝ)^27*ε) := by
    have h := sum_le_sum (fun P (hP : P ∈ (univ : Finset (OrderedTuple 2 4))) =>
      hI2 ⟨fun q => R.val (P.val q),R.property.comp P.property⟩
        ⟨fun q => V.val (P.val q),V.property.comp P.property⟩)
    norm_num [show Fintype.card (OrderedTuple 2 4)=12 by decide] at h ⊢
    linarith only [h]
  have hI3 (P Q : OrderedTuple 3 n) :
      permAnalyticInfluenceLayer (by decide : 3 ≤ 4) (a 4) P Q ≤ 4608*((2 : ℝ)^55*ε) := by
    obtain ⟨u,hu,P',Q',hsize,hbound⟩ := exists_coefficient_prefix_energy_le
      (by decide : 3 ≤ 4) (by decide : 1 ≤ 4) hn4 (a 4) (hrep.1 4) P Q
    have henergy (v : ℕ) (hv : v ≤ 3) (A B : OrderedTuple v n) :
        permCondSq (coefficientRepresentation (a 4)) A B ≤ (2 : ℝ)^55*ε := by
      by_cases hv1 : v ≤ 1
      · have h := original_layer_singleton_prefix_le (by decide : 1 ≤ 5)
          (by dsimp [d] at hfour; exact hfour) (by decide : 4 ≤ 5) hv1 F a hrep hpr A B
        norm_num
        linarith only [h,hε]
      · by_cases hv2 : v=2
        · subst v
          have h := original_quartic_higher_two_prefix_le (by decide : 4 ≤ 5) hn F a hrep hpr A B
          have hpos : 0 ≤ permCondSq
              (fun π => ∑ j ∈ range (5-4), coefficientRepresentation (a (j+5)) π) A B := by
            unfold permCondSq
            positivity
          norm_num at h hpos ⊢
          linarith only [h,hpos,hε]
        · have hv3 : v=3 := by omega
          subst v
          have h := original_quartic_quintic_three_prefix_le hn F a hrep hpr A B
          have hpos : 0 ≤ permCondSq (coefficientRepresentation (a 5)) A B := by
            unfold permCondSq
            positivity
          linarith only [h,hpos]
    have hsum := sum_le_sum (fun σ (hσ : σ ∈ (univ : Finset (Equiv.Perm (Fin 4)))) =>
      henergy (u σ) (hu σ) (P' σ) (Q' σ))
    simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_perm,Fintype.card_fin] at hsum
    norm_num at hsum hbound ⊢
    linarith only [hbound,hsum]
  have hI0sum : (∑ P : OrderedTuple 0 4, permAnalyticInfluenceLayer (by decide : 0 ≤ 4) (a 4)
      ⟨fun q => R.val (P.val q),R.property.comp P.property⟩
      ⟨fun q => V.val (P.val q),V.property.comp P.property⟩) ≤ 82944*ε := by
    have hh := quartic_prefix_influence_sum_le (by decide : 0 ≤ 4) (a 4) R V
      (fun P Q => hI_small (by decide : 0 ≤ 1) P Q)
    norm_num [Nat.descFactorial] at hh ⊢
    linarith only [hh]
  have hI1sum : (∑ P : OrderedTuple 1 4, permAnalyticInfluenceLayer (by decide : 1 ≤ 4) (a 4)
      ⟨fun q => R.val (P.val q),R.property.comp P.property⟩
      ⟨fun q => V.val (P.val q),V.property.comp P.property⟩) ≤ 331776*ε := by
    have hh := quartic_prefix_influence_sum_le (by decide : 1 ≤ 4) (a 4) R V
      (fun P Q => hI_small (by decide : 1 ≤ 1) P Q)
    norm_num [Nat.descFactorial] at hh ⊢
    linarith only [hh]
  have hI3sum : (∑ P : OrderedTuple 3 4, permAnalyticInfluenceLayer (by decide : 3 ≤ 4) (a 4)
      ⟨fun q => R.val (P.val q),R.property.comp P.property⟩
      ⟨fun q => V.val (P.val q),V.property.comp P.property⟩) ≤ 110592*((2 : ℝ)^55*ε) := by
    have hh := quartic_prefix_influence_sum_le (by decide : 3 ≤ 4) (a 4) R V hI3
    norm_num [Nat.descFactorial] at hh ⊢
    linarith only [hh]
  obtain ⟨U,G,hG,hpoint,hU⟩ := exists_quartic_restriction_high_one_part_le
    (by decide : 4 ≤ 5) (by omega : 1000000 ≤ n-4)
    (by omega : n ≤ 2*(n-4)) (a 4) (hrep.1 4) R V
  have hfrac : (2 : ℝ)^37*4^2/((n-4 : ℕ) : ℝ) ≤ 1 := by
    apply (div_le_iff₀ (by exact_mod_cast (show 0 < n-4 by omega))).mpr
    norm_num
    exact_mod_cast (show 2199023255552 ≤ n-4 by omega)
  have hUbound : (∑ π : Equiv.Perm (Fin (n-4)), U π^2)/M ≤ (2 : ℝ)^79*ε := by
    let E : ℝ := (∑ π : Equiv.Perm (Fin n), coefficientRepresentation (a 4) π^2)/N
    have hE : 0 ≤ E := by dsimp [E]; positivity
    have hfactor : ((2 : ℝ)^28*4^2+(2 : ℝ)^37*4^2/((n-4 : ℕ) : ℝ)+6144+(2 : ℝ)^27*4^3)*E ≤
        ((2 : ℝ)^28*4^2+1+6144+(2 : ℝ)^27*4^3)*ε := by
      calc
        _ ≤ ((2 : ℝ)^28*4^2+1+6144+(2 : ℝ)^27*4^3)*E :=
          mul_le_mul_of_nonneg_right (by linarith only [hfrac]) hE
        _ ≤ _ := by change E ≤ ε at hE4; gcongr
    change _/M ≤ 6*((((2 : ℝ)^28*(4 : ℝ)^2+
      ((2 : ℝ)^37*(4 : ℝ)^2)/((n-4 : ℕ) : ℝ)+6144+
      (2 : ℝ)^27*(4 : ℝ)^3)*E)+16*(4 : ℝ)*_+2*(4 : ℝ)^2*_)+4*(_+_+_+((4 : ℝ)^3/4)*_) at hU
    norm_num at hU hfactor hI2sum hI3sum ⊢
    linarith only [hU,hfactor,hIsum,hI0sum,hI1sum,hI2sum,hI3sum,hε]
  let X : Equiv.Perm (Fin (n-4)) → ℝ := fun π => coefficientRepresentation (a 4) (prefixExtendPermutation R V π)
  let Y : Equiv.Perm (Fin (n-4)) → ℝ := fun π =>
    coefficientRepresentation (a 5) (prefixExtendPermutation R V π)
  have horth : (∑ π : Equiv.Perm (Fin (n-4)), G π*Y π)=0 :=
    normalized_restriction_pairing_eq_zero (by decide : 4+0<5) (a 5) (hrep.1 5) R V G hG
  have hpair : (∑ π : Equiv.Perm (Fin (n-4)), X π*Y π)=∑ π, U π*Y π := by
    simp only [X,hpoint,add_mul,sum_add_distrib]
    change (∑ π, U π*Y π)+(∑ π, G π*Y π)=_
    rw [horth,add_zero]
  have hyoung : -2*((∑ π : Equiv.Perm (Fin (n-4)), U π^2)/M)-
      (1/2)*((∑ π, Y π^2)/M) ≤ 2*((∑ π, X π*Y π)/M) := by
    have hs := sum_le_sum (fun π (hπ : π ∈ (univ : Finset (Equiv.Perm (Fin (n-4))))) =>
      quartic_cross_term_lower_bound (U π) (Y π))
    simp only [sum_sub_distrib,← mul_sum] at hs
    have hd := div_le_div_of_nonneg_right hs hM.le
    rw [hpair]
    convert hd using 1 <;> ring
  have hEY := original_quartic_quintic_sum_prefix_le hn (by decide : 4 ≤ 5) F a hrep hpr R V
  simp only [permCondSq_eq_prefix_complement_mean] at hEY ⊢
  change (∑ π : Equiv.Perm (Fin (n-4)), (X π+Y π)^2)/M ≤ (2 : ℝ)^52*ε at hEY
  have hidentity : (∑ π : Equiv.Perm (Fin (n-4)), (X π+Y π)^2)/M =
      (∑ π, X π^2)/M+(∑ π, Y π^2)/M+2*((∑ π, X π*Y π)/M) := by
    have hpoint (x y : ℝ) : (x+y)^2=x^2+y^2+2*(x*y) := by ring
    simp only [hpoint,sum_add_distrib,← mul_sum]
    ring
  change (∑ π, X π^2)/M+(∑ π, Y π^2)/M ≤ _
  have hX : 0 ≤ (∑ π : Equiv.Perm (Fin (n-4)), X π^2)/M := by positivity
  norm_num at hEY ⊢
  linarith only [hEY,hidentity,hyoung,hUbound,hX,hε]


/-- Under the hypotheses of `original_quartic_quintic_four_prefix_le`,
`permAnalyticInfluence 5 a R V ≤ 2^100 ε` at every prefix pair of size four. -/
theorem permAnalyticInfluence_quintic_four_prefix_le {n : ℕ} (hn : 2^95 < n)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ j, CoefficientArray j n)
    (hrep : IsLayeredNormalizedRepresentation 5 F a)
    {ε : ℝ} (hpr : IsPseudoRandomPerm 5 ε F) (R V : OrderedTuple 4 n) :
    permAnalyticInfluence 5 a R V ≤ (2 : ℝ)^100*ε := by
  classical
  have hlarge : 32 ≤ n := by norm_num at hn; omega
  have hfour : 4*5 ≤ n-1 := by omega
  let R0 : OrderedTuple 0 n := ⟨Fin.elim0,by intro i; exact Fin.elim0 i⟩
  have hε : 0 ≤ ε := by
    have h := permCondSq_le_of_pseudoRandomPerm (by decide : 0 ≤ 5) (by omega : 5 ≤ n) hpr R0 R0
    exact (by unfold permCondSq; positivity : 0 ≤ permCondSq F R0 R0).trans h
  have henergy (k : ℕ) (hk : 4 ≤ k) (hkd : k ≤ 5) (u : ℕ) (hu : u ≤ 4)
      (P Q : OrderedTuple u n) : permCondSq (coefficientRepresentation (a k)) P Q ≤ (2 : ℝ)^82*ε := by
    by_cases hu1 : u ≤ 1
    · have h := original_layer_singleton_prefix_le (by decide : 1 ≤ 5) hfour hkd hu1 F a hrep hpr P Q
      norm_num
      linarith only [h,hε]
    · by_cases hu2 : u=2
      · subst u
        have h := original_quartic_higher_two_prefix_le (by decide : 4 ≤ 5) hn F a hrep hpr P Q
        simp only [show (5 : ℕ)-4=1 by decide,sum_range_one] at h
        have h4 : 0 ≤ permCondSq (coefficientRepresentation (a 4)) P Q := by unfold permCondSq; positivity
        have h5 : 0 ≤ permCondSq (coefficientRepresentation (a 5)) P Q := by unfold permCondSq; positivity
        interval_cases k <;> norm_num at h ⊢ <;> linarith only [h,h4,h5,hε]
      · by_cases hu3 : u=3
        · subst u
          have h := original_quartic_quintic_three_prefix_le hn F a hrep hpr P Q
          have h4 : 0 ≤ permCondSq (coefficientRepresentation (a 4)) P Q := by unfold permCondSq; positivity
          have h5 : 0 ≤ permCondSq (coefficientRepresentation (a 5)) P Q := by unfold permCondSq; positivity
          interval_cases k <;> norm_num at h ⊢ <;> linarith only [h,h4,h5,hε]
        · have hu4 : u=4 := by omega
          subst u
          have h := original_quartic_quintic_four_prefix_le hn F a hrep hpr P Q
          have h4 : 0 ≤ permCondSq (coefficientRepresentation (a 4)) P Q := by unfold permCondSq; positivity
          have h5 : 0 ≤ permCondSq (coefficientRepresentation (a 5)) P Q := by unfold permCondSq; positivity
          interval_cases k <;> linarith only [h,h4,h5]
  have hterm (k : ℕ) (hk : k ∈ range 6) :
      (if h : 4 ≤ k then permAnalyticInfluenceLayer h (a k) R V else 0) ≤
        115200*((2 : ℝ)^82*ε) := by
    have hkd : k ≤ 5 := by have h := mem_range.mp hk; omega
    by_cases hk2 : 4 ≤ k
    · rw [dite_eq_left hk2]
      have hnk : 2^(19*k) < n :=
        (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left 19 hkd)).trans_lt hn
      obtain ⟨u,hu,P,Q,hsize,hbound⟩ := exists_coefficient_prefix_energy_le hk2 (by omega : 1 ≤ k)
        hnk (a k) (hrep.1 k) R V
      have hsum : (∑ σ : Equiv.Perm (Fin k), permCondSq (coefficientRepresentation (a k)) (P σ) (Q σ)) ≤
          (Nat.factorial k : ℝ)*((2 : ℝ)^82*ε) := by
        have h := sum_le_sum (fun σ (hσ : σ ∈ (univ : Finset (Equiv.Perm (Fin k)))) =>
          henergy k hk2 hkd (u σ) (hu σ) (P σ) (Q σ))
        simpa only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_perm,Fintype.card_fin] using h
      have hfac : (Nat.factorial k : ℝ) ≤ 120 := by exact_mod_cast (Nat.factorial_le hkd)
      calc
        _ ≤ 8*(Nat.factorial k : ℝ)*∑ σ : Equiv.Perm (Fin k),
            permCondSq (coefficientRepresentation (a k)) (P σ) (Q σ) := hbound
        _ ≤ 8*(Nat.factorial k : ℝ)*((Nat.factorial k : ℝ)*((2 : ℝ)^82*ε)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
        _ ≤ 8*120*(120*((2 : ℝ)^82*ε)) := by gcongr
        _ = _ := by ring
    · rw [dite_eq_right hk2]
      positivity
  have h4 := hterm 4 (by decide)
  have h5 := hterm 5 (by decide)
  norm_num at h4 h5
  unfold permAnalyticInfluence
  simp only [sum_range_succ,sum_range_zero,zero_add]
  rw [dite_eq_right (by decide : ¬(4 : ℕ) ≤ 0),
    dite_eq_right (by decide : ¬(4 : ℕ) ≤ 1),
    dite_eq_right (by decide : ¬(4 : ℕ) ≤ 2),
    dite_eq_right (by decide : ¬(4 : ℕ) ≤ 3),
    dite_eq_left (by decide : (4 : ℕ) ≤ 4),
    dite_eq_left (by decide : (4 : ℕ) ≤ 5)]
  simp only [zero_add]
  have hbudget : (2*115200*(2 : ℝ)^82) ≤ (2 : ℝ)^100 := by norm_num
  have hscaled := mul_le_mul_of_nonneg_right hbudget hε
  linarith only [h4,h5,hscaled]

end
end Slice.SymmetricGroup
