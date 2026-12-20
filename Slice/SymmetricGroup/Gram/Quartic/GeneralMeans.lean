import Slice.SymmetricGroup.Gram.Quartic.Means

/-!
# Degree-four layer bounds for pseudo-random functions of degree `d ≥ 5`

Let `F : S_n → ℝ` be `ε`-pseudo-random (Definition 2.8 of Braverman–Khot–Minzer, *On Rich 2-to-1
Games*) with a layered normalized representation `a` of degree `d ≥ 5`, and `2^(19d) < n`. This
file bounds the degree-4 layer `a 4` of `F` by multiples of `ε` (the prefix `original_` in the names
refers to the layers of `F` itself, as opposed to those of a restriction of `F`):

* `original_quartic_higher_prefix_sum_sq_le`: the conditional second moment of the sum of the
  layers of degree `≥ 4` on any matching fiber `π(R) = V` with `|R| ≤ d`;
* `original_quartic_four_prefix_mean_sq_le_general`: the squared conditional mean of `a 4` on
  four-pair fibers;
* `original_quartic_coefficient_sq_le_general`: every squared coefficient `a 4 S T ^ 2`;
* `original_quartic_higher_three_prefix_le`: the sum of the conditional second moments of `a 4`
  and of the sum of the layers of degree `≥ 5`, on three-pair fibers;
* `original_quartic_prefix_energy_le`: the analytic influence layer `I^A_{P,Q}` of `a 4` for
  prefixes of size at most three.
-/

namespace Slice.SymmetricGroup
open Finset AnalyticContraction
open scoped BigOperators
noncomputable section

/-- On every matching fiber `π(R) = V` with `|R| = s ≤ d`, the conditional second moment of the
sum of the layers of `F` of degree `≥ 4` is at most `2^(39+4d) ε`. This sum is `F` minus its
layers of degree at most three, whose conditional moments are bounded by pseudo-randomness and by
`original_linear_layer_prefix_le`, `original_quadratic_layer_prefix_le` and
`original_cubic_layer_prefix_le`. -/
theorem original_quartic_higher_prefix_sum_sq_le {d n s : ℕ} (hd : 5 ≤ d) (hn : 2^(19*d) < n) (hs : s ≤ d)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ j, CoefficientArray j n)
    (hrep : IsLayeredNormalizedRepresentation d F a)
    {ε : ℝ} (hpr : IsPseudoRandomPerm d ε F) (R V : OrderedTuple s n) :
    permCondSq (fun π => coefficientRepresentation (a 4) π+(∑ j ∈ range (d-4), coefficientRepresentation (a (j+5)) π)) R V ≤
      (2 : ℝ)^(39+4*d)*ε := by
  classical
  have hdn : d ≤ n := (Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by norm_num) (by omega : d ≤ 19*d))).trans hn.le
  have hfour : 4*d ≤ n-1 := by
    calc
      _ ≤ 4*2^d := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
      _ = 2^(d+2) := by ring
      _ ≤ 2^(19*d) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ n-1 := by omega
  let B : ℝ := (2 : ℝ)^(34+4*d)
  have hB : 1 ≤ B := by dsimp [B]; exact one_le_pow₀ (by norm_num)
  let R0 : OrderedTuple 0 n := ⟨Fin.elim0,by intro i; exact Fin.elim0 i⟩
  let N : ℝ := Fintype.card (Equiv.Perm (Fin n))
  let M : ℝ := Fintype.card (Equiv.Perm (Fin (n-s)))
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
  have hlinear := original_linear_layer_prefix_le (by omega : 1 ≤ d)
    hfour hs F a hrep hpr R V
  have hquad := original_quadratic_layer_prefix_le (by omega : 4 ≤ d) hn hs F a hrep hpr R V
  have hcubic := original_cubic_layer_prefix_le hd hn hs F a hrep hpr R V
  have hF (π : Equiv.Perm (Fin n)) : F π=c+coefficientRepresentation (a 1) π+
      coefficientRepresentation (a 2) π+coefficientRepresentation (a 3) π+
        coefficientRepresentation (a 4) π+(∑ j ∈ range (d-4), coefficientRepresentation (a (j+5)) π) := by
    have h := congrFun hrep.2 π
    simp only [Finset.sum_apply] at h
    rw [show d+1=5+(d-4) by omega,sum_range_add] at h
    simp only [sum_range_succ,sum_range_zero,zero_add,hc] at h
    have heq (j : ℕ) : coefficientRepresentation (a (5+j)) π = coefficientRepresentation (a (j+5)) π := by rw [Nat.add_comm 5 j]
    simp_rw [heq] at h
    exact h
  have hsq (π : Equiv.Perm (Fin (n-s))) :
      (coefficientRepresentation (a 4) (prefixExtendPermutation R V π)+
        (∑ j ∈ range (d-4), coefficientRepresentation (a (j+5)) (prefixExtendPermutation R V π)))^2 ≤
      5*F (prefixExtendPermutation R V π)^2+5*c^2+
        5*coefficientRepresentation (a 1) (prefixExtendPermutation R V π)^2+
          5*coefficientRepresentation (a 2) (prefixExtendPermutation R V π)^2+
            5*coefficientRepresentation (a 3) (prefixExtendPermutation R V π)^2 := by
    let ρ := prefixExtendPermutation R V π
    have h := hF ρ
    have hxy : coefficientRepresentation (a 4) ρ+(∑ j ∈ range (d-4), coefficientRepresentation (a (j+5)) ρ) =
        F ρ-c-coefficientRepresentation (a 1) ρ-coefficientRepresentation (a 2) ρ-
          coefficientRepresentation (a 3) ρ := by linarith only [h]
    change (coefficientRepresentation (a 4) ρ+(∑ j ∈ range (d-4), coefficientRepresentation (a (j+5)) ρ))^2 ≤ _
    rw [hxy]
    have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin 5)))
      (f := ![F ρ,-c,-coefficientRepresentation (a 1) ρ,-coefficientRepresentation (a 2) ρ,-coefficientRepresentation (a 3) ρ])
    norm_num [Fin.sum_univ_succ] at hcs
    nlinarith only [hcs]
  have hsum := sum_le_sum (fun π (hπ : π ∈ (univ : Finset (Equiv.Perm (Fin (n-s))))) => hsq π)
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at hsum
  have hdiv := div_le_div_of_nonneg_right hsum hM.le
  have hsmall := permCondSq_le_of_pseudoRandomPerm hs (by omega : d ≤ n) hpr R V
  simp only [permCondSq_eq_prefix_complement_mean] at hsmall hlinear hquad hcubic ⊢
  change _/M ≤ (5*(∑ π, F (prefixExtendPermutation R V π)^2)+5*(M*c^2)+
    5*(∑ π, coefficientRepresentation (a 1) (prefixExtendPermutation R V π)^2)+
    5*(∑ π, coefficientRepresentation (a 2) (prefixExtendPermutation R V π)^2)+
    5*(∑ π, coefficientRepresentation (a 3) (prefixExtendPermutation R V π)^2))/M at hdiv
  have hform (x y z w : ℝ) : (5*x+5*(M*c^2)+5*y+5*z+5*w)/M =
      5*(x/M)+5*c^2+5*(y/M)+5*(z/M)+5*(w/M) := by field_simp
  rw [hform] at hdiv
  change _/M ≤ _ at hsmall hlinear hquad hcubic
  have hp1 : (2 : ℝ)^(7+4*d) ≤ B := pow_le_pow_right₀ (by norm_num) (by omega)
  have hp2 : (2 : ℝ)^(19+4*d) ≤ B := pow_le_pow_right₀ (by norm_num) (by omega)
  have hp3 : (2 : ℝ)^(34+3*d) ≤ B := pow_le_pow_right₀ (by norm_num) (by omega)
  have h1 := hlinear.trans (mul_le_mul_of_nonneg_right hp1 hε)
  have h2 := hquad.trans (mul_le_mul_of_nonneg_right hp2 hε)
  have h3 := hcubic.trans (mul_le_mul_of_nonneg_right hp3 hε)
  have hbase : ε ≤ B*ε := le_mul_of_one_le_left hε hB
  have heq : (2 : ℝ)^(39+4*d)=32*B := by dsimp [B]; ring
  rw [heq]
  change _/M ≤ _
  have hBε : 0 ≤ B*ε := by positivity
  linarith only [hdiv,hsmall,h1,h2,h3,hc2,hbase,hBε]

/-- On every four-pair fiber `π(R) = V`, the squared conditional mean of the degree-4 layer is at
most `2^(39+4d) ε`. The normalized layers of degree `≥ 5` have zero conditional mean on such
fibers, so this mean equals that of the sum of all layers of degree `≥ 4`, and Jensen's inequality
reduces the claim to `original_quartic_higher_prefix_sum_sq_le`. -/
theorem original_quartic_four_prefix_mean_sq_le_general {d n : ℕ} (hd : 5 ≤ d) (hn : 2^(19*d) < n)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ j, CoefficientArray j n)
    (hrep : IsLayeredNormalizedRepresentation d F a)
    {ε : ℝ} (hpr : IsPseudoRandomPerm d ε F) (R V : OrderedTuple 4 n) :
    permConditionalMeanArray 4 n (coefficientRepresentation (a 4)) R V^2 ≤ (2 : ℝ)^(39+4*d)*ε := by
  classical
  let M : ℝ := Fintype.card (Equiv.Perm (Fin (n-4)))
  let J : Equiv.Perm (Fin (n-4)) → ℝ := fun π =>
    ∑ j ∈ range (d-3), coefficientRepresentation (a (j+4)) (prefixExtendPermutation R V π)
  have hM : 0 < M := by dsimp [M]; positivity
  have hJsq := original_quartic_higher_prefix_sum_sq_le hd hn (by omega : 4 ≤ d) F a hrep hpr R V
  rw [permCondSq_eq_prefix_complement_mean] at hJsq
  have hJ (π : Equiv.Perm (Fin (n-4))) :
      coefficientRepresentation (a 4) (prefixExtendPermutation R V π)+
        (∑ j ∈ range (d-4), coefficientRepresentation (a (j+5)) (prefixExtendPermutation R V π))=J π := by
    dsimp only [J]
    rw [show d-3=1+(d-4) by omega,sum_range_add,sum_range_one]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [show 1+j+4=j+5 by omega]
  simp_rw [hJ] at hJsq
  change (∑ π : Equiv.Perm (Fin (n-4)), J π^2)/M ≤ _ at hJsq
  have hzero (j : ℕ) : (∑ π : Equiv.Perm (Fin (n-4)),
      coefficientRepresentation (a (j+5)) (prefixExtendPermutation R V π))=0 := by
    have h := normalized_conditional_sum_eq_zero (by omega : 4<j+5) (a (j+5)) (hrep.1 (j+5)) R V
    have ht : (∑ π ∈ univ.filter (fun π : Equiv.Perm (Fin n) => ∀ i, π (R.val i)=V.val i), coefficientRepresentation (a (j+5)) π) =
        ∑ π : permConstraintFiber R V, coefficientRepresentation (a (j+5)) π.val :=
      sum_subtype (p := fun π : Equiv.Perm (Fin n) => ∀ i, π (R.val i)=V.val i)
        (univ.filter (fun π : Equiv.Perm (Fin n) => ∀ i, π (R.val i)=V.val i)) (by intro π; simp)
        (coefficientRepresentation (a (j+5)))
    rw [ht,sum_prefixPermutationEquiv] at h
    exact h
  have hmean : (∑ π : Equiv.Perm (Fin (n-4)), coefficientRepresentation (a 4) (prefixExtendPermutation R V π))=∑ π, J π := by
    dsimp only [J]
    rw [show d-3=1+(d-4) by omega]
    simp only [sum_range_add,sum_range_one]
    rw [sum_add_distrib]
    have hz : (∑ π : Equiv.Perm (Fin (n-4)), ∑ j ∈ range (d-4),
        coefficientRepresentation (a (1+j+4)) (prefixExtendPermutation R V π))=0 := by
      rw [sum_comm]
      apply sum_eq_zero
      intro j hj
      have he : 1+j+4=j+5 := by omega
      rw [he]
      exact hzero j
    rw [hz,add_zero]
  rw [permConditionalMeanArray_eq_prefix_mean,hmean]
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Equiv.Perm (Fin (n-4))))) (f := J)
  change (∑ π, J π)^2 ≤ M*(∑ π, J π^2) at hcs
  have hclear := (div_le_iff₀ hM).mp hJsq
  rw [div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos hM)).mpr
  nlinarith only [hcs,mul_le_mul_of_nonneg_left hclear hM.le]

/-- Every coefficient of the degree-4 layer satisfies `a 4 S T ^ 2 ≤ 2^(39+4d) ε`. The coefficient
is recovered from the four-pair conditional means over the reorderings of `T`
(`normalized_coefficient_le_moved_conditional_means`), each bounded by
`original_quartic_four_prefix_mean_sq_le_general`. -/
theorem original_quartic_coefficient_sq_le_general {d n : ℕ} (hd : 5 ≤ d) (hn : 2^(19*d) < n)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ j, CoefficientArray j n)
    (hrep : IsLayeredNormalizedRepresentation d F a)
    {ε : ℝ} (hpr : IsPseudoRandomPerm d ε F) (S T : OrderedTuple 4 n) :
    a 4 S T^2 ≤ (2 : ℝ)^(39+4*d)*ε := by
  classical
  have hnpos : 0 < 2^(19*d) := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have h := normalized_coefficient_le_moved_conditional_means (by decide : 1 ≤ 4)
    (by exact (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left 19 (by omega : 4 ≤ d))).trans_lt hn : 2^(19*4) < n) (a 4) (hrep.1 4) S T
  have hterm (σ : Equiv.Perm (Fin 4)) :
      permConditionalMeanArray 4 n (coefficientRepresentation (a 4)) S (orderedTupleReindex σ T)^2 /
        (n : ℝ)^σ.supportFinset.card ≤ (2 : ℝ)^(39+4*d)*ε := by
    have hden : (1 : ℝ) ≤ (n : ℝ)^σ.supportFinset.card := one_le_pow₀ hn1
    have hmean := original_quartic_four_prefix_mean_sq_le_general hd hn F a hrep hpr S (orderedTupleReindex σ T)
    exact (div_le_self (sq_nonneg _) hden).trans hmean
  have hsum := sum_le_sum (fun σ (hσ : σ ∈ (univ : Finset (Equiv.Perm (Fin 4)))) => hterm σ)
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_perm,Fintype.card_fin] at hsum
  norm_num at h hsum
  have hη : 0 ≤ (2 : ℝ)^(39+4*d)*ε := by
    have ht := original_quartic_four_prefix_mean_sq_le_general hd hn F a hrep hpr S T
    exact (sq_nonneg _).trans ht
  nlinarith only [h,hsum,hη]


/-- On every three-pair fiber `π(R) = V`, the conditional second moments of the degree-4 layer and
of the sum of the layers of degree `≥ 5` add up to at most `2^(42+4d) ε`. The proof expands the
conditional moment of their sum (`original_quartic_higher_prefix_sum_sq_le`); in the cross term
the restricted quartic is split by `exists_quartic_restriction_high_two_part_le` into a part of
degree at most one, which is orthogonal to the restricted higher layers, and a part of small
conditional energy, which Young's inequality absorbs. -/
theorem original_quartic_higher_three_prefix_le {d n : ℕ} (hd5 : 5 ≤ d) (hn : 2^(19*d) < n)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ j, CoefficientArray j n)
    (hrep : IsLayeredNormalizedRepresentation d F a)
    {ε : ℝ} (hpr : IsPseudoRandomPerm d ε F) (R V : OrderedTuple 3 n) :
    permCondSq (coefficientRepresentation (a 4)) R V+
      permCondSq (fun π => ∑ j ∈ range (d-4), coefficientRepresentation (a (j+5)) π) R V ≤ (2 : ℝ)^(42+4*d)*ε := by
  classical
  have hd : 4 ≤ d := by omega
  have hn4 : 2^76 < n := (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left 19 hd)).trans_lt hn
  have hlarge : 1236950581251 ≤ n := by norm_num at hn4; omega
  have hfour : 4*d ≤ n-1 := by
    calc
      _ ≤ 4*2^d := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
      _ = 2^(d+2) := by ring
      _ ≤ 2^(19*d) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ n-1 := by omega
  let R0 : OrderedTuple 0 n := ⟨Fin.elim0,by intro i; exact Fin.elim0 i⟩
  let N : ℝ := Fintype.card (Equiv.Perm (Fin n))
  let M : ℝ := Fintype.card (Equiv.Perm (Fin (n-3)))
  have hN : 0 < N := by dsimp [N]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hglobal : (∑ π : Equiv.Perm (Fin n), F π^2)/N ≤ ε := by
    simpa [permCondSq,N] using permCondSq_le_of_pseudoRandomPerm (by omega : 0 ≤ d)
      (by omega : d ≤ n) hpr R0 R0
  have hε : 0 ≤ ε := (by positivity : 0 ≤ (∑ π : Equiv.Perm (Fin n), F π^2)/N).trans hglobal
  have hE4 : (∑ π : Equiv.Perm (Fin n), coefficientRepresentation (a 4) π^2)/N ≤ ε :=
    (div_le_div_of_nonneg_right (layer_secondMoment_le (by omega : 4 ≤ d) F a hrep) hN.le).trans hglobal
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
      · have h := original_layer_singleton_prefix_le (by omega : 1 ≤ d)
          hfour (by omega : 4 ≤ d) hv1 F a hrep hpr A B
        norm_num
        linarith only [h,hε]
      · have hv2 : v=2 := by omega
        subst v
        have h := original_quartic_higher_two_prefix_le (by omega : 4 ≤ d) hn F a hrep hpr A B
        have hpos : 0 ≤ permCondSq
            (fun π => ∑ j ∈ range (d-4), coefficientRepresentation (a (j+5)) π) A B := by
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
    ∑ j ∈ range (d-4), coefficientRepresentation (a (j+5)) (prefixExtendPermutation R V π)
  have horth : (∑ π : Equiv.Perm (Fin (n-3)), G π*Y π)=0 := by
    simp only [Y,mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro j hj
    exact normalized_restriction_pairing_eq_zero (by omega : 3+1<j+5)
      (a (j+5)) (hrep.1 (j+5)) R V G hG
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
  have hEY := original_quartic_higher_prefix_sum_sq_le hd5 hn (by omega : 3 ≤ d) F a hrep hpr R V
  simp only [permCondSq_eq_prefix_complement_mean] at hEY ⊢
  change (∑ π : Equiv.Perm (Fin (n-3)), (X π+Y π)^2)/M ≤ (2 : ℝ)^(39+4*d)*ε at hEY
  have hidentity : (∑ π : Equiv.Perm (Fin (n-3)), (X π+Y π)^2)/M =
      (∑ π, X π^2)/M+(∑ π, Y π^2)/M+2*((∑ π, X π*Y π)/M) := by
    have hpoint (x y : ℝ) : (x+y)^2=x^2+y^2+2*(x*y) := by ring
    simp only [hpoint,sum_add_distrib,← mul_sum]
    ring
  change (∑ π, X π^2)/M+(∑ π, Y π^2)/M ≤ _
  have hX : 0 ≤ (∑ π : Equiv.Perm (Fin (n-3)), X π^2)/M := by positivity
  let B : ℝ := (2 : ℝ)^(39+4*d)
  have hp : (2 : ℝ)^50 ≤ B := pow_le_pow_right₀ (by norm_num) (by omega)
  have hUB := hUbound.trans (mul_le_mul_of_nonneg_right hp hε)
  have hBε : 0 ≤ B*ε := by positivity
  change _ ≤ B*ε at hEY
  have heq : (2 : ℝ)^(42+4*d)=8*B := by dsimp [B]; ring
  rw [heq]
  linarith only [hEY,hidentity,hyoung,hUB,hX,hBε]

/-- For prefixes `P, Q` of size `j ≤ 3`, the analytic influence layer `I^A_{P,Q}` of the degree-4
layer is at most `4608 · 2^(42+4d) ε`. By `exists_coefficient_prefix_energy_le` it is bounded by
conditional second moments of `a 4` on fibers of at most three pairs, which
`original_layer_singleton_prefix_le`, `original_quartic_higher_two_prefix_le` and
`original_quartic_higher_three_prefix_le` control. -/
theorem original_quartic_prefix_energy_le {d n j : ℕ} (hd : 5 ≤ d)
    (hn : 2^(19*d) < n) (hj : j ≤ 3)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ j, CoefficientArray j n)
    (hrep : IsLayeredNormalizedRepresentation d F a)
    {ε : ℝ} (hpr : IsPseudoRandomPerm d ε F) (P Q : OrderedTuple j n) :
    permAnalyticInfluenceLayer (by omega : j ≤ 4) (a 4) P Q ≤
      4608*((2 : ℝ)^(42+4*d)*ε) := by
  classical
  let B : ℝ := (2 : ℝ)^(42+4*d)
  let T : ℝ := B*ε
  have hdn : d ≤ n := (Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by norm_num) (by omega : d ≤ 19*d))).trans hn.le
  have hfour : 4*d ≤ n-1 := by
    calc
      _ ≤ 4*2^d := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
      _ = 2^(d+2) := by ring
      _ ≤ 2^(19*d) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ n-1 := by omega
  let R0 : OrderedTuple 0 n := ⟨Fin.elim0,by intro i; exact Fin.elim0 i⟩
  have hε : 0 ≤ ε := by
    have hh := permCondSq_le_of_pseudoRandomPerm (Nat.zero_le d) hdn hpr R0 R0
    exact (by unfold permCondSq; positivity : 0 ≤ permCondSq F R0 R0).trans hh
  have hn4 : 2^(19*4) < n :=
    (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left 19 (by omega : 4 ≤ d))).trans_lt hn
  have hB18 : (18 : ℝ) ≤ B := by
    have hb : (2 : ℝ)^5 ≤ B := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at hb
    linarith only [hb]
  have hB27 : (2 : ℝ)^27 ≤ B := pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨u,hu,P',Q',hsize,hbound⟩ := exists_coefficient_prefix_energy_le
    (by omega : j ≤ 4) (by decide : 1 ≤ 4) hn4 (a 4) (hrep.1 4) P Q
  have henergy (v : ℕ) (hv : v ≤ 3) (A C : OrderedTuple v n) :
      permCondSq (coefficientRepresentation (a 4)) A C ≤ T := by
    by_cases hv1 : v ≤ 1
    · exact (original_layer_singleton_prefix_le (by omega : 1 ≤ d) hfour
        (by omega : 4 ≤ d) hv1 F a hrep hpr A C).trans
          (mul_le_mul_of_nonneg_right hB18 hε)
    · by_cases hv2 : v=2
      · subst v
        have h := original_quartic_higher_two_prefix_le (by omega : 4 ≤ d) hn F a hrep hpr A C
        have hpos : 0 ≤ permCondSq
            (fun π => ∑ j ∈ range (d-4), coefficientRepresentation (a (j+5)) π) A C := by
          unfold permCondSq
          positivity
        exact (by linarith only [h,hpos] : permCondSq (coefficientRepresentation (a 4)) A C ≤ (2 : ℝ)^27*ε).trans
          (mul_le_mul_of_nonneg_right hB27 hε)
      · have hv3 : v=3 := by omega
        subst v
        have h := original_quartic_higher_three_prefix_le (by omega : 5 ≤ d) hn F a hrep hpr A C
        have hpos : 0 ≤ permCondSq
            (fun π => ∑ j ∈ range (d-4), coefficientRepresentation (a (j+5)) π) A C := by
          unfold permCondSq
          positivity
        change _+_ ≤ T at h
        linarith only [h,hpos]
  have hsum := sum_le_sum (fun σ (hσ : σ ∈ (univ : Finset (Equiv.Perm (Fin 4)))) =>
    henergy (u σ) ((hu σ).trans hj) (P' σ) (Q' σ))
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_perm,Fintype.card_fin] at hsum
  norm_num at hsum hbound
  linarith only [hbound,hsum]

end
end Slice.SymmetricGroup
