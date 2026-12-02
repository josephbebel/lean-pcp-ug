import Slice.SymmetricGroup.Gram.Quartic.Means
import Slice.SymmetricGroup.Gram.Quartic.FourPrefix

/-!
# Degree five at prefixes of size five

Let `F` be `ε`-pseudorandom at degree five, `n > 2^95`, with normalized layered representation
`a`, and fix a prefix pair of size five. The restriction of the quartic layer to that prefix is a
constant plus a part `U` whose second moment is bounded through the analytic influences of the
quartic layer at the sub-prefixes (`exists_quartic_restriction_high_one_part_le`); the constant is
controlled through the conditional mean of the quartic layer. This bounds the conditional second
moment of the quartic layer, and subtracting it from the bound
`original_quartic_quintic_sum_prefix_le` on the quartic plus quintic restriction bounds the quintic
layer: `permCondSq (coefficientRepresentation (a 5)) R V ≤ 2^83 ε`
(`original_quintic_five_prefix_le`). At a prefix of size five only the quintic layer contributes to
the analytic influence, so `permAnalyticInfluence 5 a R V ≤ 2^100 ε`
(`permAnalyticInfluence_quintic_five_prefix_le`).
-/

namespace Slice.SymmetricGroup
open Finset AnalyticContraction
open scoped BigOperators
noncomputable section

/-- If `F` is `ε`-pseudorandom at degree five, `n > 2^95`, with normalized layered representation
`a` of degree five, then `permCondSq (coefficientRepresentation (a 5)) R V ≤ 2^83 ε` at every prefix
pair of size five. -/
theorem original_quintic_five_prefix_le {n : ℕ} (hn : 2^95 < n)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ j, CoefficientArray j n)
    (hrep : IsLayeredNormalizedRepresentation 5 F a)
    {ε : ℝ} (hpr : IsPseudoRandomPerm 5 ε F) (R V : OrderedTuple 5 n) :
    permCondSq (coefficientRepresentation (a 5)) R V ≤ (2 : ℝ)^83*ε := by
  classical
  let d : ℕ := 5
  have hn4 : 2^76 < n := (by norm_num : (2 : ℕ)^76 ≤ 2^95).trans_lt hn
  have hlarge : 10000000000000 ≤ n := by norm_num at hn; omega
  have hfour : 4*d ≤ n-1 := by dsimp [d]; omega
  let R0 : OrderedTuple 0 n := ⟨Fin.elim0,by intro i; exact Fin.elim0 i⟩
  let N : ℝ := Fintype.card (Equiv.Perm (Fin n))
  let M : ℝ := Fintype.card (Equiv.Perm (Fin (n-5)))
  have hN : 0 < N := by dsimp [N]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hglobal : (∑ π : Equiv.Perm (Fin n), F π^2)/N ≤ ε := by
    simpa [permCondSq,N] using permCondSq_le_of_pseudoRandomPerm (by decide : 0 ≤ 5)
      (by omega : 5 ≤ n) hpr R0 R0
  have hε : 0 ≤ ε := (by positivity : 0 ≤ (∑ π : Equiv.Perm (Fin n), F π^2)/N).trans hglobal
  have hE4 : (∑ π : Equiv.Perm (Fin n), coefficientRepresentation (a 4) π^2)/N ≤ ε :=
    (div_le_div_of_nonneg_right (layer_secondMoment_le (by decide : 4 ≤ 5) F a hrep) hN.le).trans hglobal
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
  have hIsum : (∑ i : Fin 5, permAnalyticInfluenceLayer (by decide : 1 ≤ 4) (a 4)
      (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i))) ≤ 414720*ε := by
    have h := sum_le_sum (fun i (hi : i ∈ (univ : Finset (Fin 5))) =>
      hI_small le_rfl (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i)))
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,show (5 : ℝ)*(82944*ε)=414720*ε by ring] using h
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
  have hI2sum : (∑ P : OrderedTuple 2 5, permAnalyticInfluenceLayer (by decide : 2 ≤ 4) (a 4)
      ⟨fun q => R.val (P.val q),R.property.comp P.property⟩
      ⟨fun q => V.val (P.val q),V.property.comp P.property⟩) ≤ 92160*((2 : ℝ)^27*ε) := by
    have h := sum_le_sum (fun P (hP : P ∈ (univ : Finset (OrderedTuple 2 5))) =>
      hI2 ⟨fun q => R.val (P.val q),R.property.comp P.property⟩
        ⟨fun q => V.val (P.val q),V.property.comp P.property⟩)
    norm_num [show Fintype.card (OrderedTuple 2 5)=20 by decide] at h ⊢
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
  have hI0sum : (∑ P : OrderedTuple 0 5, permAnalyticInfluenceLayer (by decide : 0 ≤ 4) (a 4)
      ⟨fun q => R.val (P.val q),R.property.comp P.property⟩
      ⟨fun q => V.val (P.val q),V.property.comp P.property⟩) ≤ 82944*ε := by
    have hh := quartic_prefix_influence_sum_le (by decide : 0 ≤ 4) (a 4) R V
      (fun P Q => hI_small (by decide : 0 ≤ 1) P Q)
    norm_num [Nat.descFactorial] at hh ⊢
    linarith only [hh]
  have hI1sum : (∑ P : OrderedTuple 1 5, permAnalyticInfluenceLayer (by decide : 1 ≤ 4) (a 4)
      ⟨fun q => R.val (P.val q),R.property.comp P.property⟩
      ⟨fun q => V.val (P.val q),V.property.comp P.property⟩) ≤ 414720*ε := by
    have hh := quartic_prefix_influence_sum_le (by decide : 1 ≤ 4) (a 4) R V
      (fun P Q => hI_small (by decide : 1 ≤ 1) P Q)
    norm_num [Nat.descFactorial] at hh ⊢
    linarith only [hh]
  have hI3sum : (∑ P : OrderedTuple 3 5, permAnalyticInfluenceLayer (by decide : 3 ≤ 4) (a 4)
      ⟨fun q => R.val (P.val q),R.property.comp P.property⟩
      ⟨fun q => V.val (P.val q),V.property.comp P.property⟩) ≤ 276480*((2 : ℝ)^55*ε) := by
    have hh := quartic_prefix_influence_sum_le (by decide : 3 ≤ 4) (a 4) R V hI3
    norm_num [Nat.descFactorial] at hh ⊢
    linarith only [hh]
  obtain ⟨U,G,hG,hpoint,hU⟩ := exists_quartic_restriction_high_one_part_le
    (by decide : 5 ≤ 5) (by omega : 1000000 ≤ n-5)
    (by omega : n ≤ 2*(n-5)) (a 4) (hrep.1 4) R V
  have hfrac : (2 : ℝ)^37*5^2/((n-5 : ℕ) : ℝ) ≤ 1 := by
    apply (div_le_iff₀ (by exact_mod_cast (show 0 < n-5 by omega))).mpr
    norm_num
    exact_mod_cast (show 3435973836800 ≤ n-5 by omega)
  have hUbound : (∑ π : Equiv.Perm (Fin (n-5)), U π^2)/M ≤ 3*(2 : ℝ)^79*ε := by
    let E : ℝ := (∑ π : Equiv.Perm (Fin n), coefficientRepresentation (a 4) π^2)/N
    have hE : 0 ≤ E := by dsimp [E]; positivity
    have hfactor : ((2 : ℝ)^28*5^2+(2 : ℝ)^37*5^2/((n-5 : ℕ) : ℝ)+6144+(2 : ℝ)^27*5^3)*E ≤
        ((2 : ℝ)^28*5^2+1+6144+(2 : ℝ)^27*5^3)*ε := by
      calc
        _ ≤ ((2 : ℝ)^28*5^2+1+6144+(2 : ℝ)^27*5^3)*E :=
          mul_le_mul_of_nonneg_right (by linarith only [hfrac]) hE
        _ ≤ _ := by change E ≤ ε at hE4; gcongr
    change _/M ≤ 6*((((2 : ℝ)^28*(5 : ℝ)^2+
      ((2 : ℝ)^37*(5 : ℝ)^2)/((n-5 : ℕ) : ℝ)+6144+
      (2 : ℝ)^27*(5 : ℝ)^3)*E)+16*(5 : ℝ)*_+2*(5 : ℝ)^2*_)+4*(_+_+_+((5 : ℝ)^3/4)*_) at hU
    norm_num at hU hfactor hI2sum hI3sum ⊢
    linarith only [hU,hfactor,hIsum,hI0sum,hI1sum,hI2sum,hI3sum,hε]

  let X : Equiv.Perm (Fin (n-5)) → ℝ := fun π =>
    coefficientRepresentation (a 4) (prefixExtendPermutation R V π)
  let Y : Equiv.Perm (Fin (n-5)) → ℝ := fun π =>
    coefficientRepresentation (a 5) (prefixExtendPermutation R V π)
  have hraw (S T : Fin 4 → Fin n) : rawCoefficient (a 4) S T^2 ≤ (2 : ℝ)^52*ε := by
    by_cases hS : Function.Injective S
    · by_cases hT : Function.Injective T
      · simpa only [rawCoefficient,dite_eq_left hS,dite_eq_left hT] using
          original_quartic_coefficient_sq_le hn F a hrep hpr ⟨S,hS⟩ ⟨T,hT⟩
      · simp only [rawCoefficient,dite_eq_left hS,dite_eq_right hT,zero_pow (by decide : 2 ≠ 0)]
        positivity
    · simp only [rawCoefficient,dite_eq_right hS,zero_pow (by decide : 2 ≠ 0)]
      positivity
  have hmean := normalized_quartic_prefix_mean_sq_le (by decide : 5 ≤ 5)
    (by omega : 10000000 ≤ n-5) (a 4) (hrep.1 4) R V (by positivity : 0 ≤ (2 : ℝ)^52*ε) hraw
  have hmeansq : ((∑ π : Equiv.Perm (Fin (n-5)), X π)/M)^2 ≤ (2 : ℝ)^73*ε := by
    change ((∑ π, X π)/M)^2 ≤ _ at hmean
    norm_num at hmean ⊢
    linarith only [hmean,hε]
  obtain ⟨g,hg⟩ := exists_coefficientRepresentation_of_mem_permDegreeLE_zero G hG
  let c : ℝ := coefficientRepresentation g (Equiv.refl (Fin (n-5)))
  have hGc (π : Equiv.Perm (Fin (n-5))) : G π=c := by
    rw [hg]
    simp [c,coefficientRepresentation,permMonomial]
  have hmeanX : (∑ π : Equiv.Perm (Fin (n-5)), X π)/M=(∑ π, U π)/M+c := by
    simp only [X,hpoint,hGc,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
    change ((∑ π, U π)+M*c)/M=_
    field_simp
  have hsecondX : (∑ π : Equiv.Perm (Fin (n-5)), X π^2)/M=
      (∑ π, U π^2)/M+2*c*((∑ π, U π)/M)+c^2 := by
    have hsquare (x : ℝ) : (x+c)^2=x^2+(2*c)*x+c^2 := by ring
    simp only [X,hpoint,hGc,hsquare,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
    change ((∑ π, U π^2)+2*c*(∑ π, U π)+M*c^2)/M=_
    field_simp
  have hcenter : (∑ π : Equiv.Perm (Fin (n-5)), X π^2)/M ≤
      ((∑ π, X π)/M)^2+(∑ π, U π^2)/M := by
    rw [hsecondX,hmeanX]
    nlinarith only [sq_nonneg ((∑ π : Equiv.Perm (Fin (n-5)), U π)/M)]
  have hquartic : (∑ π : Equiv.Perm (Fin (n-5)), X π^2)/M ≤ (2 : ℝ)^81*ε := by
    norm_num at hmeansq hUbound ⊢
    linarith only [hcenter,hmeansq,hUbound,hε]
  have hsum := original_quartic_quintic_sum_prefix_le hn (by decide : 5 ≤ 5) F a hrep hpr R V
  rw [permCondSq_eq_prefix_complement_mean] at hsum
  change (∑ π : Equiv.Perm (Fin (n-5)), (X π+Y π)^2)/M ≤ _ at hsum
  have hsquare (π : Equiv.Perm (Fin (n-5))) :
      Y π^2 ≤ 2*(X π+Y π)^2+2*X π^2 := by
    nlinarith only [sq_nonneg (2*X π+Y π)]
  have hYs := sum_le_sum (fun π (hπ : π ∈ (univ : Finset (Equiv.Perm (Fin (n-5))))) => hsquare π)
  simp only [sum_add_distrib,← mul_sum] at hYs
  have hYdiv := div_le_div_of_nonneg_right hYs hM.le
  simp only [add_div,mul_div_assoc] at hYdiv
  rw [permCondSq_eq_prefix_complement_mean]
  change (∑ π : Equiv.Perm (Fin (n-5)), Y π^2)/M ≤ _
  norm_num at hsum hquartic ⊢
  linarith only [hYdiv,hsum,hquartic,hε]

/-- Under the hypotheses of `original_quintic_five_prefix_le`,
`permAnalyticInfluence 5 a R V ≤ 2^100 ε` at every prefix pair of size five. -/
theorem permAnalyticInfluence_quintic_five_prefix_le {n : ℕ} (hn : 2^95 < n)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ j, CoefficientArray j n)
    (hrep : IsLayeredNormalizedRepresentation 5 F a)
    {ε : ℝ} (hpr : IsPseudoRandomPerm 5 ε F) (R V : OrderedTuple 5 n) :
    permAnalyticInfluence 5 a R V ≤ (2 : ℝ)^100*ε := by
  classical
  have hlarge : 32 ≤ n := by norm_num at hn; omega
  have hfour : 4*5 ≤ n-1 := by omega
  let R0 : OrderedTuple 0 n := ⟨Fin.elim0,by intro i; exact Fin.elim0 i⟩
  have hε : 0 ≤ ε := by
    have h := permCondSq_le_of_pseudoRandomPerm (by decide : 0 ≤ 5) (by omega : 5 ≤ n) hpr R0 R0
    exact (by unfold permCondSq; positivity : 0 ≤ permCondSq F R0 R0).trans h
  have henergy (u : ℕ) (hu : u ≤ 5) (P Q : OrderedTuple u n) :
      permCondSq (coefficientRepresentation (a 5)) P Q ≤ (2 : ℝ)^83*ε := by
    by_cases hu1 : u ≤ 1
    · have h := original_layer_singleton_prefix_le (by decide : 1 ≤ 5) hfour
        (by decide : 5 ≤ 5) hu1 F a hrep hpr P Q
      norm_num
      linarith only [h,hε]
    · by_cases hu2 : u=2
      · subst u
        have h := original_quartic_higher_two_prefix_le (by decide : 4 ≤ 5) hn F a hrep hpr P Q
        simp only [show (5 : ℕ)-4=1 by decide,sum_range_one] at h
        have h4 : 0 ≤ permCondSq (coefficientRepresentation (a 4)) P Q := by unfold permCondSq; positivity
        norm_num at h ⊢
        linarith only [h,h4,hε]
      · by_cases hu3 : u=3
        · subst u
          have h := original_quartic_quintic_three_prefix_le hn F a hrep hpr P Q
          have h4 : 0 ≤ permCondSq (coefficientRepresentation (a 4)) P Q := by unfold permCondSq; positivity
          norm_num at h ⊢
          linarith only [h,h4,hε]
        · by_cases hu4 : u=4
          · subst u
            have h := original_quartic_quintic_four_prefix_le hn F a hrep hpr P Q
            have h4 : 0 ≤ permCondSq (coefficientRepresentation (a 4)) P Q := by unfold permCondSq; positivity
            norm_num at h ⊢
            linarith only [h,h4,hε]
          · have hu5 : u=5 := by omega
            subst u
            exact original_quintic_five_prefix_le hn F a hrep hpr P Q
  obtain ⟨u,hu,P,Q,hsize,hbound⟩ := exists_coefficient_prefix_energy_le (by decide : 5 ≤ 5)
    (by decide : 1 ≤ 5) hn (a 5) (hrep.1 5) R V
  have hsum : (∑ σ : Equiv.Perm (Fin 5), permCondSq (coefficientRepresentation (a 5)) (P σ) (Q σ)) ≤
      120*((2 : ℝ)^83*ε) := by
    have h := sum_le_sum (fun σ (hσ : σ ∈ (univ : Finset (Equiv.Perm (Fin 5)))) =>
      henergy (u σ) (hu σ) (P σ) (Q σ))
    simpa only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_perm,Fintype.card_fin,
      show Nat.factorial 5=120 by decide,Nat.cast_ofNat] using h
  have hterm : permAnalyticInfluenceLayer (by decide : 5 ≤ 5) (a 5) R V ≤
      115200*((2 : ℝ)^83*ε) := by
    norm_num at hbound
    linarith only [hbound,hsum]
  unfold permAnalyticInfluence
  simp only [sum_range_succ,sum_range_zero,zero_add]
  rw [dite_eq_right (by decide : ¬(5 : ℕ) ≤ 0),
    dite_eq_right (by decide : ¬(5 : ℕ) ≤ 1),
    dite_eq_right (by decide : ¬(5 : ℕ) ≤ 2),
    dite_eq_right (by decide : ¬(5 : ℕ) ≤ 3),
    dite_eq_right (by decide : ¬(5 : ℕ) ≤ 4),
    dite_eq_left (by decide : (5 : ℕ) ≤ 5)]
  simp only [zero_add]
  have hbudget : 115200*(2 : ℝ)^83 ≤ (2 : ℝ)^100 := by norm_num
  have hscaled := mul_le_mul_of_nonneg_right hbudget hε
  linarith only [hterm,hscaled]

end
end Slice.SymmetricGroup
