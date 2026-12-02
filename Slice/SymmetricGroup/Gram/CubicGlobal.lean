import Slice.SymmetricGroup.Gram.QuadraticPrefix
import Slice.SymmetricGroup.Gram.LinearPrefix

/-!
# Analytic globalness of pseudo-random functions of degree three

This file proves the degree-3 case of the comparison between pseudo-randomness and analytic
globalness (Remark 6.7 of Filmus–Kindler–Lifshitz–Minzer, *Hypercontractivity on the symmetric
group*): if `F` on `S_n` has degree `≤ 3`, is `ε`-pseudo-random and `2^57 < n`, then every
analytic influence of its layered normalized representation at `s ∈ {2, 3}` pairs is at most
`2³⁶ ε` (`permAnalyticInfluence_cubic_le`).

## Main results

* `original_layer_singleton_prefix_le`: every layer of a pseudo-random function has conditional
  second moment at most `18ε` at zero or one fixed pair.
* `original_quadratic_two_prefix_le`: the quadratic layer has conditional second moment at most
  `2¹⁵ ε` at two fixed pairs.
* `quadratic_three_mask_interpolation`, `permCondSq_quadratic_three_amplified`: a quadratic
  function that is `ε`-pseudo-random at two pairs has conditional second moment at most `3136 ε` at
  three pairs; the proof writes the value at the empty mask as a signed combination of the averages
  over masks of size 1, 2 and 3.
* `permAnalyticInfluence_cubic_le`: the cubic layer is `F` minus its lower layers, which gives its
  conditional second moments; the influence bound then follows from
  `exists_coefficient_prefix_energy_le`.
-/

namespace Slice.SymmetricGroup
open Finset Polynomial
open scoped BigOperators
noncomputable section

/-- For a pseudo-random `F` of degree `≤ d` with `4d ≤ n - 1`, every layer `a k`, `k ≤ d`, has
conditional second moment at most `18ε` on every fiber with `u ≤ 1` fixed pairs. -/
theorem original_layer_singleton_prefix_le {d k n u : ℕ} (hd : 1 ≤ d)
    (hn : 4*d ≤ n-1) (hk : k ≤ d) (hu : u ≤ 1)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ j, CoefficientArray j n)
    (hrep : IsLayeredNormalizedRepresentation d F a)
    {ε : ℝ} (hpr : IsPseudoRandomPerm d ε F) (P Q : OrderedTuple u n) :
    permCondSq (coefficientRepresentation (a k)) P Q ≤ 18*ε := by
  classical
  let R0 : OrderedTuple 0 n := ⟨Fin.elim0,by intro i; exact Fin.elim0 i⟩
  let E : ℝ := (∑ π : Equiv.Perm (Fin n), F π^2)/(Fintype.card (Equiv.Perm (Fin n)) : ℝ)
  have hmean : E ≤ ε := by
    simpa [E,permCondSq] using permCondSq_le_of_pseudoRandomPerm (Nat.zero_le d) (by omega : d ≤ n) hpr R0 R0
  have hε : 0 ≤ ε := (by dsimp [E]; positivity : 0 ≤ E).trans hmean
  by_cases hu0 : u=0
  · subst u
    have hlayer := div_le_div_of_nonneg_right (layer_secondMoment_le hk F a hrep)
      (by positivity : (0 : ℝ) ≤ Fintype.card (Equiv.Perm (Fin n)))
    have hglobal : (∑ π : Equiv.Perm (Fin n), coefficientRepresentation (a k) π^2) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤ 18*ε := by
      change _ ≤ E at hlayer
      linarith only [hlayer,hmean,hε]
    simpa [permCondSq] using hglobal
  · have hu1 : u=1 := by omega
    subst u
    have hjoint := singleton_layer_secondMoments_le hn F a hrep P Q
    have hsingle :
        (∑ ρ : Equiv.Perm (Fin (n-1)),
          coefficientRepresentation (a k) (prefixExtendPermutation P Q ρ)^2) /
            (Fintype.card (Equiv.Perm (Fin (n-1))) : ℝ) ≤
        ∑ j ∈ range (d+1),
          (∑ ρ : Equiv.Perm (Fin (n-1)),
            coefficientRepresentation (a j) (prefixExtendPermutation P Q ρ)^2) /
              (Fintype.card (Equiv.Perm (Fin (n-1))) : ℝ) :=
      single_le_sum (f := fun j : ℕ =>
        (∑ ρ : Equiv.Perm (Fin (n-1)),
          coefficientRepresentation (a j) (prefixExtendPermutation P Q ρ)^2) /
            (Fintype.card (Equiv.Perm (Fin (n-1))) : ℝ))
        (fun j hj => by positivity) (mem_range.mpr (by omega))
    have hsmall := permCondSq_le_of_pseudoRandomPerm hd (by omega : d ≤ n) hpr P Q
    rw [permCondSq_eq_prefix_complement_mean]
    change _ ≤ 2*permCondSq F P Q+16*E at hjoint
    linarith only [hsingle,hjoint,hsmall,hmean]

/-- For `2 ≤ d`, `2^(19d) < n` and `ε`-pseudo-random `F` of degree `≤ d`, the quadratic layer
`coefficientRepresentation (a 2)` has conditional second moment at most `2¹⁵ ε` on every fiber with
two fixed pairs. -/
theorem original_quadratic_two_prefix_le {d n : ℕ} (hd : 2 ≤ d) (hn : 2^(19*d) < n)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ j, CoefficientArray j n)
    (hrep : IsLayeredNormalizedRepresentation d F a)
    {ε : ℝ} (hpr : IsPseudoRandomPerm d ε F) (R V : OrderedTuple 2 n) :
    permCondSq (coefficientRepresentation (a 2)) R V ≤ 32768*ε := by
  classical
  have hlarge : 16 ≤ n := by
    have hpow : 2^4 ≤ 2^(19*d) := Nat.pow_le_pow_right (by norm_num) (by omega)
    norm_num at hpow
    omega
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
    simpa [permCondSq,N] using permCondSq_le_of_pseudoRandomPerm (Nat.zero_le d) (by omega : d ≤ n) hpr R0 R0
  have hε : 0 ≤ ε := (by positivity : 0 ≤ (∑ π : Equiv.Perm (Fin n), F π^2)/N).trans hglobal
  have hc2 : c^2 ≤ ε := by
    have h := div_le_div_of_nonneg_right (layer_secondMoment_le (Nat.zero_le d) F a hrep) hN.le
    simp only [hc,sum_const,card_univ,nsmul_eq_mul] at h
    change N*c^2/N ≤ _ at h
    rw [mul_div_cancel_left₀ _ hN.ne'] at h
    exact h.trans hglobal
  have hE2 : (∑ π : Equiv.Perm (Fin n), coefficientRepresentation (a 2) π^2)/N ≤ ε :=
    (div_le_div_of_nonneg_right (layer_secondMoment_le hd F a hrep) hN.le).trans hglobal
  have hlin : IsPseudoRandomPerm 1 (18*ε) (coefficientRepresentation (a 1)) := by
    intro P Q
    exact original_layer_singleton_prefix_le (by omega : 1 ≤ d) hfour (by omega : 1 ≤ d) le_rfl F a hrep hpr P Q
  have hlinear := permCondSq_linear_amplified (by decide : 1 ≤ 2) (by omega : 2*2 ≤ n)
    (coefficientRepresentation_mem_permDegreeLE (a 1)) hlin R V
  norm_num at hlinear
  have hI (P Q : OrderedTuple 1 n) :
      permAnalyticInfluenceLayer (by decide : 1 ≤ 2) (a 2) P Q ≤ 576*ε := by
    obtain ⟨u,hu,P',Q',hsize,hbound⟩ := exists_coefficient_prefix_energy_le
      (by decide : 1 ≤ 2) (by decide : 1 ≤ 2)
      (by
        have hpow : 2^(19*2) ≤ 2^(19*d) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        omega : 2^(19*2) < n) (a 2) (hrep.1 2) P Q
    have hsum := sum_le_sum (fun σ (hσ : σ ∈ (univ : Finset (Equiv.Perm (Fin 2)))) =>
      original_layer_singleton_prefix_le (by omega : 1 ≤ d) hfour hd
        (hu σ) F a hrep hpr (P' σ) (Q' σ))
    simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_perm,Fintype.card_fin] at hsum
    norm_num at hsum hbound
    linarith only [hbound,hsum]
  have hIsum : (∑ i : Fin 2, permAnalyticInfluenceLayer (by decide : 1 ≤ 2) (a 2)
      (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i))) ≤ 1152*ε := by
    have h := sum_le_sum (fun i (hi : i ∈ (univ : Finset (Fin 2))) => hI (orderedTupleSingleton (R.val i)) (orderedTupleSingleton (V.val i)))
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h]
  have hmeanF :
      (∑ ρ : Equiv.Perm (Fin (n-2)), F (prefixExtendPermutation R V ρ)) =
        (∑ ρ : Equiv.Perm (Fin (n-2)), c)+
          (∑ ρ : Equiv.Perm (Fin (n-2)), coefficientRepresentation (a 1) (prefixExtendPermutation R V ρ))+
            (∑ ρ : Equiv.Perm (Fin (n-2)), coefficientRepresentation (a 2) (prefixExtendPermutation R V ρ)) := by
    have hterm (j : ℕ) (hj : j ∈ range (d+1)) :
        (∑ ρ : Equiv.Perm (Fin (n-2)), coefficientRepresentation (a j) (prefixExtendPermutation R V ρ)) =
          (if j=0 then ∑ ρ : Equiv.Perm (Fin (n-2)), c else 0)+
          (if j=1 then ∑ ρ : Equiv.Perm (Fin (n-2)), coefficientRepresentation (a 1) (prefixExtendPermutation R V ρ) else 0)+
          (if j=2 then ∑ ρ : Equiv.Perm (Fin (n-2)), coefficientRepresentation (a 2) (prefixExtendPermutation R V ρ) else 0) := by
      by_cases h0 : j=0
      · subst j
        simp only [hc,ite_true,show ¬(0 : ℕ)=1 by decide,show ¬(0 : ℕ)=2 by decide,ite_false,add_zero]
      · by_cases h1 : j=1
        · subst j
          simp
        · by_cases h2 : j=2
          · subst j
            simp
          · have h := normalized_conditional_sum_eq_zero (by omega : 2<j) (a j) (hrep.1 j) R V
            have ht : (∑ π ∈ univ.filter (fun π : Equiv.Perm (Fin n) => ∀ i, π (R.val i)=V.val i),
                coefficientRepresentation (a j) π) = ∑ π : permConstraintFiber R V, coefficientRepresentation (a j) π.val :=
              sum_subtype (p := fun π : Equiv.Perm (Fin n) => ∀ i, π (R.val i)=V.val i)
                (univ.filter (fun π : Equiv.Perm (Fin n) => ∀ i, π (R.val i)=V.val i))
                (by intro π; simp) (coefficientRepresentation (a j))
            rw [ht,sum_prefixPermutationEquiv] at h
            simp only [h,h0,h1,h2,ite_false,add_zero]
    have hpoint (ρ : Equiv.Perm (Fin (n-2))) :
        F (prefixExtendPermutation R V ρ) =
          ∑ j ∈ range (d+1), coefficientRepresentation (a j) (prefixExtendPermutation R V ρ) := by
      simpa only [Finset.sum_apply] using congrFun hrep.2 (prefixExtendPermutation R V ρ)
    simp_rw [hpoint]
    rw [sum_comm,sum_congr rfl hterm,sum_add_distrib,sum_add_distrib]
    simp [show 1 < d+1 by omega,show 2 < d+1 by omega]
  let J : Equiv.Perm (Fin (n-2)) → ℝ := fun ρ => F (prefixExtendPermutation R V ρ)-c-
    coefficientRepresentation (a 1) (prefixExtendPermutation R V ρ)
  have hmean : (∑ ρ : Equiv.Perm (Fin (n-2)), coefficientRepresentation (a 2) (prefixExtendPermutation R V ρ))=∑ ρ, J ρ := by
    dsimp only [J]
    simp only [sum_sub_distrib]
    linarith only [hmeanF]
  have hpoint (ρ : Equiv.Perm (Fin (n-2))) : J ρ^2 ≤
      3*F (prefixExtendPermutation R V ρ)^2+3*c^2+
        3*coefficientRepresentation (a 1) (prefixExtendPermutation R V ρ)^2 := by
    dsimp only [J]
    nlinarith [sq_nonneg (F (prefixExtendPermutation R V ρ)+c),
      sq_nonneg (F (prefixExtendPermutation R V ρ)+coefficientRepresentation (a 1) (prefixExtendPermutation R V ρ)),
      sq_nonneg (c-coefficientRepresentation (a 1) (prefixExtendPermutation R V ρ))]
  have hsum := sum_le_sum (fun ρ (hρ : ρ ∈ (univ : Finset (Equiv.Perm (Fin (n-2))))) => hpoint ρ)
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at hsum
  have hdiv := div_le_div_of_nonneg_right hsum hM.le
  have hsmall := permCondSq_le_of_pseudoRandomPerm hd (by omega : d ≤ n) hpr R V
  rw [permCondSq_eq_prefix_complement_mean] at hlinear hsmall
  have hJsq : (∑ ρ, J ρ^2)/M ≤ 13830*ε := by
    change _/M ≤ (3*(∑ ρ, F (prefixExtendPermutation R V ρ)^2)+3*(M*c^2)+
      3*(∑ ρ, coefficientRepresentation (a 1) (prefixExtendPermutation R V ρ)^2))/M at hdiv
    have hform (x y : ℝ) : (3*x+3*(M*c^2)+3*y)/M = 3*(x/M)+3*c^2+3*(y/M) := by field_simp
    rw [hform] at hdiv
    change _/M ≤ _ at hlinear hsmall
    linarith only [hdiv,hlinear,hsmall,hc2]
  have hmeansq : ((∑ ρ, J ρ)/M)^2 ≤ 13830*ε := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Equiv.Perm (Fin (n-2))))) (f := J)
    change (∑ ρ, J ρ)^2 ≤ M*(∑ ρ, J ρ^2) at hcs
    have hclear := (div_le_iff₀ hM).mp hJsq
    rw [div_pow]
    apply (div_le_iff₀ (sq_pos_of_pos hM)).mpr
    nlinarith only [hcs,mul_le_mul_of_nonneg_left hclear hM.le]
  have hquad := quadratic_restriction_secondMoment_le (by omega : 8 ≤ n-2)
    (by omega : n ≤ 2*(n-2-1)) (a 2) (hrep.1 2) R V
  rw [hmean] at hquad
  change _ ≤ ((∑ ρ, J ρ)/M)^2+(48+768*(2 : ℝ)^2)*
    ((∑ π, coefficientRepresentation (a 2) π^2)/N)+6*(2 : ℝ)*_ at hquad
  norm_num at hquad
  simp only [Fin.sum_univ_two] at hIsum
  linarith only [hquad,hmeansq,hE2,hIsum,hε]

/-- A function `f` on subsets of `Fin 3` of degree `≤ 2` satisfies
`f ∅ = 3 A₁ - 3 A₂ + A₃`, where `A_k` is the average of `f` over subsets of size `k`. -/
theorem quadratic_three_mask_interpolation {f : Finset (Fin 3) → ℝ}
    (hf : f ∈ maskDegreeLE 3 2) :
    f ∅ = 3*maskSliceAverage 3 1 f-3*maskSliceAverage 3 2 f+maskSliceAverage 3 3 f := by
  obtain ⟨P,hP,hval⟩ := maskSliceAverage_eq_polynomial_of_mem hf
  have hnat : P.natDegree < 3 := by
    by_cases hz : P=0
    · simp [hz]
    · exact (Polynomial.natDegree_lt_iff_degree_lt hz).mpr hP
  rw [← maskSliceAverage_zero f,hval 0 (by decide),hval 1 (by decide),hval 2 (by decide),hval 3 le_rfl]
  rw [P.as_sum_range_C_mul_X_pow' hnat]
  simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,mul_one,pow_one,
    eval_add,eval_mul,eval_C,eval_X,eval_pow]
  norm_num
  ring

/-- If `F` has degree `≤ 2`, `6 ≤ n` and `F` is `ε`-pseudo-random at two pairs, then
`permCondSq F S T ≤ 3136 ε` for every pair of ordered `3`-tuples. -/
theorem permCondSq_quadratic_three_amplified {n : ℕ} (hn : 6 ≤ n)
    {F : Equiv.Perm (Fin n) → ℝ} (hF : F ∈ permDegreeLE n 2)
    {ε : ℝ} (hpr : IsPseudoRandomPerm 2 ε F) (S T : OrderedTuple 3 n) :
    permCondSq F S T ≤ 3136*ε := by
  classical
  let C := {C : OrderedTuple 3 n // ∀ a, C.val a ∉ univ.image S.val}
  let P := permConstraintFiber S T
  let N : ℝ := (Fintype.card C : ℝ)*Fintype.card P
  let G : C → P → Finset (Fin 3) → ℝ :=
    fun b π M => F (π.val*switchProduct S.val b.val.val M)
  have hCcard : Fintype.card C = (n-3).descFactorial 3 := by
    dsimp [C]
    rw [card_outside_orderedTuple,card_image_of_injective _ S.property]
    simp
  have hCpos : 0 < (Fintype.card C : ℝ) := by
    rw [hCcard]
    exact_mod_cast Nat.descFactorial_pos.mpr (show 3 ≤ n-3 by omega)
  have hPpos : 0 < (Fintype.card P : ℝ) := by
    dsimp [P]
    rw [card_permConstraintFiber]
    positivity
  have hN : 0 < N := mul_pos hCpos hPpos
  have hmean (M : Finset (Fin 3)) (hM : 1 ≤ M.card) :
      (∑ b : C, ∑ π : P, G b π M^2)/N ≤ 64*ε := by
    have hcond := permCondSq_le_of_pseudoRandomPerm (k := 3-M.card)
      (by omega : 3-M.card ≤ 2) (by omega : 2 ≤ n) hpr
      (maskRetainedTuple M S) (maskRetainedTuple M T)
    simpa only [show (2 : ℝ)^(2*3)=64 by norm_num] using mean_switch_sq_le_of_permCondSq hn M S T F hcond
  have hslice (t : ℕ) (ht : t ≤ 3) (htlow : 1 ≤ t) :
      (∑ b : C, ∑ π : P, maskSliceAverage 3 t (G b π)^2)/N ≤ 64*ε := by
    let U := powersetCard t (univ : Finset (Fin 3))
    have hc : 0 < (Nat.choose 3 t : ℝ) := by exact_mod_cast Nat.choose_pos ht
    calc
      _ ≤ (∑ b : C, ∑ π : P, maskSliceAverage 3 t (fun M => G b π M^2))/N := by
        apply div_le_div_of_nonneg_right _ hN.le
        exact sum_le_sum (fun b hb => sum_le_sum (fun π hπ => maskSliceAverage_sq_le ht (G b π)))
      _ = (∑ M ∈ U, (∑ b : C, ∑ π : P, G b π M^2)/N)/(Nat.choose 3 t : ℝ) := by
        simp only [maskSliceAverage,div_eq_mul_inv,sum_mul]
        calc
          _ = ∑ b : C, ∑ M ∈ U, ∑ π : P, G b π M^2*(Nat.choose 3 t : ℝ)⁻¹*N⁻¹ := by
            apply sum_congr rfl
            intro b hb
            exact sum_comm
          _ = ∑ M ∈ U, ∑ b : C, ∑ π : P, G b π M^2*(Nat.choose 3 t : ℝ)⁻¹*N⁻¹ := sum_comm
          _ = _ := by
            apply sum_congr rfl
            intro M hM
            apply sum_congr rfl
            intro b hb
            apply sum_congr rfl
            intro π hπ
            ring
      _ ≤ (∑ M ∈ U, (64 : ℝ)*ε)/(Nat.choose 3 t : ℝ) := by
        apply div_le_div_of_nonneg_right _ hc.le
        apply sum_le_sum
        intro M hM
        have hcard : M.card=t := (mem_powersetCard.mp hM).2
        exact hmean M (by omega)
      _ = _ := by
        simp only [sum_const,nsmul_eq_mul,U,card_powersetCard,card_univ,Fintype.card_fin]
        field_simp
  have hpoint (b : C) (π : P) : F π.val^2 ≤
      7*(3*maskSliceAverage 3 1 (G b π)^2+3*maskSliceAverage 3 2 (G b π)^2+
        maskSliceAverage 3 3 (G b π)^2) := by
    have hmem := permDegreeLE_switch_mem_maskDegreeLE hF S.val b.val.val S.property b.val.property
      (by intro i j hij; exact b.property j (mem_image.mpr ⟨i,mem_univ _,hij⟩)) π.val
    have hid := quadratic_three_mask_interpolation hmem
    change G b π ∅ = _ at hid
    simp only [G,switchProduct_empty,mul_one] at hid
    rw [hid]
    nlinarith [sq_nonneg (maskSliceAverage 3 1 (G b π)+maskSliceAverage 3 2 (G b π)),
      sq_nonneg (maskSliceAverage 3 1 (G b π)-maskSliceAverage 3 3 (G b π)),
      sq_nonneg (maskSliceAverage 3 2 (G b π)+maskSliceAverage 3 3 (G b π))]
  have hsource : (∑ b : C, ∑ π : P, F π.val^2)/N = permCondSq F S T := by
    rw [permCondSq_eq_permConstraintFiber_avg]
    simp only [sum_const,nsmul_eq_mul,N]
    dsimp [P]
    field_simp
  have hsum := sum_le_sum (fun b (hb : b ∈ (univ : Finset C)) =>
    sum_le_sum (fun π (hπ : π ∈ (univ : Finset P)) => hpoint b π))
  simp only [mul_add,sum_add_distrib,← mul_sum] at hsum
  have hdiv := div_le_div_of_nonneg_right hsum hN.le
  have h1 := hslice 1 (by decide) le_rfl
  have h2 := hslice 2 (by decide) (by decide)
  have h3 := hslice 3 le_rfl (by decide)
  have hform (x y z : ℝ) : (7*(3*x)+7*(3*y)+7*z)/N = 21*(x/N)+21*(y/N)+7*(z/N) := by ring
  rw [hsource,hform] at hdiv
  linarith only [hdiv,h1,h2,h3]

/-- Remark 6.7 in degree three: if `2^57 < n`, `2 ≤ s ≤ 3` and `F` of degree `≤ 3` is
`ε`-pseudo-random with layered normalized representation `a`, then
`permAnalyticInfluence 3 a R V ≤ 2³⁶ ε`. -/
theorem permAnalyticInfluence_cubic_le {n s : ℕ} (hn : 2^57 < n)
    (hs : 2 ≤ s) (hs3 : s ≤ 3)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ j, CoefficientArray j n)
    (hrep : IsLayeredNormalizedRepresentation 3 F a)
    {ε : ℝ} (hpr : IsPseudoRandomPerm 3 ε F) (R V : OrderedTuple s n) :
    permAnalyticInfluence 3 a R V ≤ (2 : ℝ)^36*ε := by
  classical
  have hlarge : 16 ≤ n := by norm_num at hn; omega
  have hfour : 4*3 ≤ n-1 := by omega
  let R0 : OrderedTuple 0 n := ⟨Fin.elim0,by intro i; exact Fin.elim0 i⟩
  let N : ℝ := Fintype.card (Equiv.Perm (Fin n))
  let c : ℝ := coefficientRepresentation (a 0) (Equiv.refl (Fin n))
  have hN : 0 < N := by dsimp [N]; positivity
  have hc (π : Equiv.Perm (Fin n)) : coefficientRepresentation (a 0) π=c := by
    simp [c,coefficientRepresentation,permMonomial]
  have hglobal : (∑ π : Equiv.Perm (Fin n), F π^2)/N ≤ ε := by
    simpa [permCondSq,N] using permCondSq_le_of_pseudoRandomPerm (by decide : 0 ≤ 3) (by omega : 3 ≤ n) hpr R0 R0
  have hε : 0 ≤ ε := (by positivity : 0 ≤ (∑ π : Equiv.Perm (Fin n), F π^2)/N).trans hglobal
  have hc2 : c^2 ≤ ε := by
    have h := div_le_div_of_nonneg_right (layer_secondMoment_le (by decide : 0 ≤ 3) F a hrep) hN.le
    simp only [hc,sum_const,card_univ,nsmul_eq_mul] at h
    change N*c^2/N ≤ _ at h
    rw [mul_div_cancel_left₀ _ hN.ne'] at h
    exact h.trans hglobal
  have hlin : IsPseudoRandomPerm 1 (18*ε) (coefficientRepresentation (a 1)) := by
    intro P Q
    exact original_layer_singleton_prefix_le (by decide : 1 ≤ 3) hfour (by decide : 1 ≤ 3) le_rfl F a hrep hpr P Q
  have hlinear (u : ℕ) (hu : u ≤ 3) (P Q : OrderedTuple u n) :
      permCondSq (coefficientRepresentation (a 1)) P Q ≤ 41472*ε := by
    by_cases hz : u=0
    · subst u
      have h := original_layer_singleton_prefix_le (by decide : 1 ≤ 3) hfour (by decide : 1 ≤ 3)
        (by decide : 0 ≤ 1) F a hrep hpr P Q
      linarith only [h,hε]
    · have h := permCondSq_linear_amplified (by omega : 1 ≤ u) (by omega : 2*u ≤ n)
        (coefficientRepresentation_mem_permDegreeLE (a 1)) hlin P Q
      have hscalar : (4 : ℝ)*(u : ℝ)^2*2^(2*u)*18 ≤ 41472 := by
        interval_cases u <;> norm_num
      have hscaled := mul_le_mul_of_nonneg_right hscalar hε
      nlinarith only [h,hscaled]
  have hquad : IsPseudoRandomPerm 2 (32768*ε) (coefficientRepresentation (a 2)) :=
    fun P Q => original_quadratic_two_prefix_le (by decide : 2 ≤ 3) hn F a hrep hpr P Q
  have hquadratic (u : ℕ) (hu : u ≤ 3) (P Q : OrderedTuple u n) :
      permCondSq (coefficientRepresentation (a 2)) P Q ≤ 102760448*ε := by
    by_cases hu2 : u ≤ 2
    · have h := permCondSq_le_of_pseudoRandomPerm hu2 (by omega : 2 ≤ n) hquad P Q
      linarith only [h,hε]
    · have hu3 : u=3 := by omega
      subst u
      have h := permCondSq_quadratic_three_amplified (by omega : 6 ≤ n)
        (coefficientRepresentation_mem_permDegreeLE (a 2)) hquad P Q
      linarith only [h]
  have hF (π : Equiv.Perm (Fin n)) : F π = c+coefficientRepresentation (a 1) π+
      coefficientRepresentation (a 2) π+coefficientRepresentation (a 3) π := by
    have h := congrFun hrep.2 π
    simpa only [Finset.sum_apply,sum_range_succ,sum_range_zero,zero_add,hc] using h
  have hcubic (u : ℕ) (hu : u ≤ 3) (P Q : OrderedTuple u n) :
      permCondSq (coefficientRepresentation (a 3)) P Q ≤ 206000000*ε := by
    have hsmall := permCondSq_le_of_pseudoRandomPerm hu (by omega : 3 ≤ n) hpr P Q
    have h1 := hlinear u hu P Q
    have h2 := hquadratic u hu P Q
    rw [permCondSq_eq_prefix_complement_mean] at hsmall h1 h2 ⊢
    let M : ℝ := Fintype.card (Equiv.Perm (Fin (n-u)))
    have hM : 0 < M := by dsimp [M]; positivity
    have hpoint (ρ : Equiv.Perm (Fin (n-u))) :
        coefficientRepresentation (a 3) (prefixExtendPermutation P Q ρ)^2 ≤
          6*F (prefixExtendPermutation P Q ρ)^2+6*c^2+
            6*coefficientRepresentation (a 1) (prefixExtendPermutation P Q ρ)^2+
              2*coefficientRepresentation (a 2) (prefixExtendPermutation P Q ρ)^2 := by
      let π := prefixExtendPermutation P Q ρ
      have hj : (F π-c-coefficientRepresentation (a 1) π)^2 ≤
          3*F π^2+3*c^2+3*coefficientRepresentation (a 1) π^2 := by
        nlinarith [sq_nonneg (F π+c),sq_nonneg (F π+coefficientRepresentation (a 1) π),
          sq_nonneg (c-coefficientRepresentation (a 1) π)]
      have hlast : coefficientRepresentation (a 3) π^2 ≤
          2*coefficientRepresentation (a 2) π^2+2*(F π-c-coefficientRepresentation (a 1) π)^2 := by
        rw [hF]
        nlinarith [sq_nonneg (coefficientRepresentation (a 3) π+2*coefficientRepresentation (a 2) π)]
      change coefficientRepresentation (a 3) π^2 ≤ _
      linarith only [hj,hlast]
    have hsum := sum_le_sum (fun ρ (hρ : ρ ∈ (univ : Finset (Equiv.Perm (Fin (n-u))))) => hpoint ρ)
    simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at hsum
    have hdiv := div_le_div_of_nonneg_right hsum hM.le
    change _/M ≤ (6*(∑ ρ, F (prefixExtendPermutation P Q ρ)^2)+6*(M*c^2)+
      6*(∑ ρ, coefficientRepresentation (a 1) (prefixExtendPermutation P Q ρ)^2)+
        2*(∑ ρ, coefficientRepresentation (a 2) (prefixExtendPermutation P Q ρ)^2))/M at hdiv
    have hform (x y z : ℝ) : (6*x+6*(M*c^2)+6*y+2*z)/M =
        6*(x/M)+6*c^2+6*(y/M)+2*(z/M) := by field_simp
    rw [hform] at hdiv
    change _/M ≤ _ at h1 h2 hsmall ⊢
    linarith only [hdiv,h1,h2,hsmall,hc2,hε]
  have hI2 : (if h : s ≤ 2 then permAnalyticInfluenceLayer h (a 2) R V else 0) ≤
      32*(102760448*ε) := by
    by_cases hsk : s ≤ 2
    · rw [dite_eq_left hsk]
      obtain ⟨u,hu,P,Q,hsize,hbound⟩ := exists_coefficient_prefix_energy_le hsk (by decide : 1 ≤ 2)
        (by norm_num at hn ⊢; omega : 2^(19*2) < n) (a 2) (hrep.1 2) R V
      have hsum := sum_le_sum (fun σ (hσ : σ ∈ (univ : Finset (Equiv.Perm (Fin 2)))) =>
        hquadratic (u σ) ((hu σ).trans hs3) (P σ) (Q σ))
      simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_perm,Fintype.card_fin] at hsum
      norm_num at hsum hbound
      linarith only [hbound,hsum]
    · rw [dite_eq_right hsk]
      positivity
  have hI3 : permAnalyticInfluenceLayer hs3 (a 3) R V ≤ 288*(206000000*ε) := by
    obtain ⟨u,hu,P,Q,hsize,hbound⟩ := exists_coefficient_prefix_energy_le hs3 (by decide : 1 ≤ 3)
      (by convert hn using 1) (a 3) (hrep.1 3) R V
    have hsum := sum_le_sum (fun σ (hσ : σ ∈ (univ : Finset (Equiv.Perm (Fin 3)))) =>
      hcubic (u σ) ((hu σ).trans hs3) (P σ) (Q σ))
    simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_perm,Fintype.card_fin] at hsum
    norm_num at hsum hbound
    linarith only [hbound,hsum]
  unfold permAnalyticInfluence
  simp only [sum_range_succ,sum_range_zero,zero_add,
    dite_eq_right (show ¬s ≤ 0 by omega),dite_eq_right (show ¬s ≤ 1 by omega),dite_eq_left hs3]
  norm_num only [show (2 : ℝ)^36=68719476736 by norm_num]
  linarith only [hI2,hI3,hε]

end
end Slice.SymmetricGroup
