import Slice.SymmetricGroup.Gram.Quartic.ThreePrefix
import Slice.SymmetricGroup.Gram.Prefix.Means

/-!
# The degree-four layer at total degree five, and means of fixed-head parts

Let `F : S_n → ℝ` be `ε`-pseudo-random (Definition 2.8 of Braverman–Khot–Minzer, *On Rich 2-to-1
Games*) with a layered normalized representation `a` of degree 5, and `2^95 < n`. This file bounds
by `2^52 ε` the conditional second moment of `a 4 + a 5` on fibers of at most five pairs
(`original_quartic_quintic_sum_prefix_le`), the squared four-pair conditional means of `a 4`
(`original_quartic_four_prefix_mean_sq_le`), and every squared coefficient of `a 4`
(`original_quartic_coefficient_sq_le`).

It also bounds the mean of a fixed-head part `coefficientPrefixPart` of a normalized array by its
largest squared coefficient (`normalized_prefixPart_mean_sq_le`), and deduces the same for the
whole restriction of a degree-4 array to a fiber of at most five pairs
(`normalized_quartic_prefix_mean_sq_le`).
-/

namespace Slice.SymmetricGroup
open Finset AnalyticContraction
open scoped BigOperators
noncomputable section

/-- For `F` `ε`-pseudo-random with a layered normalized representation of degree 5 and `2^95 < n`,
the conditional second moment of `a 4 + a 5` on every fiber `π(R) = V` with `|R| = s ≤ 5` is at
most `2^52 ε`. This sum is `F` minus its layers of degree at most three, whose conditional moments
are bounded by pseudo-randomness and the lower-degree prefix bounds. -/
theorem original_quartic_quintic_sum_prefix_le {n s : ℕ} (hn : 2^95 < n) (hs : s ≤ 5)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ j, CoefficientArray j n)
    (hrep : IsLayeredNormalizedRepresentation 5 F a)
    {ε : ℝ} (hpr : IsPseudoRandomPerm 5 ε F) (R V : OrderedTuple s n) :
    permCondSq (fun π => coefficientRepresentation (a 4) π+coefficientRepresentation (a 5) π) R V ≤
      (2 : ℝ)^52*ε := by
  classical
  have hlarge : 32 ≤ n := by norm_num at hn; omega
  let R0 : OrderedTuple 0 n := ⟨Fin.elim0,by intro i; exact Fin.elim0 i⟩
  let N : ℝ := Fintype.card (Equiv.Perm (Fin n))
  let M : ℝ := Fintype.card (Equiv.Perm (Fin (n-s)))
  let c : ℝ := coefficientRepresentation (a 0) (Equiv.refl (Fin n))
  have hN : 0 < N := by dsimp [N]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hc (π : Equiv.Perm (Fin n)) : coefficientRepresentation (a 0) π=c := by
    simp [c,coefficientRepresentation,permMonomial]
  have hglobal : (∑ π : Equiv.Perm (Fin n), F π^2)/N ≤ ε := by
    simpa [permCondSq,N] using permCondSq_le_of_pseudoRandomPerm (by decide : 0 ≤ 5)
      (by omega : 5 ≤ n) hpr R0 R0
  have hε : 0 ≤ ε := (by positivity : 0 ≤ (∑ π : Equiv.Perm (Fin n), F π^2)/N).trans hglobal
  have hc2 : c^2 ≤ ε := by
    have h := div_le_div_of_nonneg_right (layer_secondMoment_le (by decide : 0 ≤ 5) F a hrep) hN.le
    simp only [hc,sum_const,card_univ,nsmul_eq_mul] at h
    change N*c^2/N ≤ _ at h
    rw [mul_div_cancel_left₀ _ hN.ne'] at h
    exact h.trans hglobal
  have hlinear := original_linear_layer_prefix_le (by decide : 1 ≤ 5)
    (by omega : 4*5 ≤ n-1) hs F a hrep hpr R V
  have hquad := original_quadratic_layer_prefix_le (by decide : 4 ≤ 5) hn hs F a hrep hpr R V
  have hcubic := original_cubic_layer_prefix_le (by decide : 5 ≤ 5) hn hs F a hrep hpr R V
  have hF (π : Equiv.Perm (Fin n)) : F π=c+coefficientRepresentation (a 1) π+
      coefficientRepresentation (a 2) π+coefficientRepresentation (a 3) π+
        coefficientRepresentation (a 4) π+coefficientRepresentation (a 5) π := by
    have h := congrFun hrep.2 π
    simp only [sum_range_succ,sum_range_zero,Finset.sum_apply,zero_add,hc] at h
    exact h
  have hsq (π : Equiv.Perm (Fin (n-s))) :
      (coefficientRepresentation (a 4) (prefixExtendPermutation R V π)+
        coefficientRepresentation (a 5) (prefixExtendPermutation R V π))^2 ≤
      5*F (prefixExtendPermutation R V π)^2+5*c^2+
        5*coefficientRepresentation (a 1) (prefixExtendPermutation R V π)^2+
          5*coefficientRepresentation (a 2) (prefixExtendPermutation R V π)^2+
            5*coefficientRepresentation (a 3) (prefixExtendPermutation R V π)^2 := by
    let ρ := prefixExtendPermutation R V π
    have h := hF ρ
    have hxy : coefficientRepresentation (a 4) ρ+coefficientRepresentation (a 5) ρ =
        F ρ-c-coefficientRepresentation (a 1) ρ-coefficientRepresentation (a 2) ρ-
          coefficientRepresentation (a 3) ρ := by linarith only [h]
    change (coefficientRepresentation (a 4) ρ+coefficientRepresentation (a 5) ρ)^2 ≤ _
    rw [hxy]
    have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin 5)))
      (f := ![F ρ,-c,-coefficientRepresentation (a 1) ρ,-coefficientRepresentation (a 2) ρ,-coefficientRepresentation (a 3) ρ])
    norm_num [Fin.sum_univ_succ] at hcs
    nlinarith only [hcs]
  have hsum := sum_le_sum (fun π (hπ : π ∈ (univ : Finset (Equiv.Perm (Fin (n-s))))) => hsq π)
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at hsum
  have hdiv := div_le_div_of_nonneg_right hsum hM.le
  have hsmall := permCondSq_le_of_pseudoRandomPerm hs (by omega : 5 ≤ n) hpr R V
  simp only [permCondSq_eq_prefix_complement_mean] at hsmall hlinear hquad hcubic ⊢
  change _/M ≤ (5*(∑ π, F (prefixExtendPermutation R V π)^2)+5*(M*c^2)+
    5*(∑ π, coefficientRepresentation (a 1) (prefixExtendPermutation R V π)^2)+
    5*(∑ π, coefficientRepresentation (a 2) (prefixExtendPermutation R V π)^2)+
    5*(∑ π, coefficientRepresentation (a 3) (prefixExtendPermutation R V π)^2))/M at hdiv
  have hform (x y z w : ℝ) : (5*x+5*(M*c^2)+5*y+5*z+5*w)/M =
      5*(x/M)+5*c^2+5*(y/M)+5*(z/M)+5*(w/M) := by field_simp
  rw [hform] at hdiv
  change _/M ≤ _ at hsmall hlinear hquad hcubic
  norm_num at hcubic hquad hlinear ⊢
  linarith only [hdiv,hsmall,hlinear,hquad,hcubic,hc2,hε]

/-- At total degree five (with `2^95 < n`), the squared conditional mean of the degree-4 layer on
every four-pair fiber is at most `2^52 ε`. The degree-5 layer has zero conditional mean on such
fibers, so Jensen's inequality reduces the claim to `original_quartic_quintic_sum_prefix_le`. -/
theorem original_quartic_four_prefix_mean_sq_le {n : ℕ} (hn : 2^95 < n)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ j, CoefficientArray j n)
    (hrep : IsLayeredNormalizedRepresentation 5 F a)
    {ε : ℝ} (hpr : IsPseudoRandomPerm 5 ε F) (R V : OrderedTuple 4 n) :
    permConditionalMeanArray 4 n (coefficientRepresentation (a 4)) R V^2 ≤ (2 : ℝ)^52*ε := by
  classical
  let M : ℝ := Fintype.card (Equiv.Perm (Fin (n-4)))
  let J : Equiv.Perm (Fin (n-4)) → ℝ := fun π =>
    coefficientRepresentation (a 4) (prefixExtendPermutation R V π)+
      coefficientRepresentation (a 5) (prefixExtendPermutation R V π)
  have hM : 0 < M := by dsimp [M]; positivity
  have hJsq := original_quartic_quintic_sum_prefix_le hn (by decide : 4 ≤ 5) F a hrep hpr R V
  rw [permCondSq_eq_prefix_complement_mean] at hJsq
  change (∑ π : Equiv.Perm (Fin (n-4)), J π^2)/M ≤ _ at hJsq
  have hzero : (∑ π : Equiv.Perm (Fin (n-4)),
      coefficientRepresentation (a 5) (prefixExtendPermutation R V π))=0 := by
    have h := normalized_conditional_sum_eq_zero (by decide : 4<5) (a 5) (hrep.1 5) R V
    have ht : (∑ π ∈ univ.filter (fun π : Equiv.Perm (Fin n) => ∀ i, π (R.val i)=V.val i), coefficientRepresentation (a 5) π) =
        ∑ π : permConstraintFiber R V, coefficientRepresentation (a 5) π.val :=
      sum_subtype (p := fun π : Equiv.Perm (Fin n) => ∀ i, π (R.val i)=V.val i)
        (univ.filter (fun π : Equiv.Perm (Fin n) => ∀ i, π (R.val i)=V.val i)) (by intro π; simp)
        (coefficientRepresentation (a 5))
    rw [ht,sum_prefixPermutationEquiv] at h
    exact h
  have hmean : (∑ π : Equiv.Perm (Fin (n-4)), coefficientRepresentation (a 4) (prefixExtendPermutation R V π))=∑ π, J π := by
    simp only [J,sum_add_distrib,hzero,add_zero]
  rw [permConditionalMeanArray_eq_prefix_mean,hmean]
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Equiv.Perm (Fin (n-4))))) (f := J)
  change (∑ π, J π)^2 ≤ M*(∑ π, J π^2) at hcs
  have hclear := (div_le_iff₀ hM).mp hJsq
  rw [div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos hM)).mpr
  nlinarith only [hcs,mul_le_mul_of_nonneg_left hclear hM.le]

/-- At total degree five (with `2^95 < n`), every coefficient of the degree-4 layer satisfies
`a 4 S T ^ 2 ≤ 2^52 ε`. It is recovered from the four-pair conditional means over the reorderings of
`T` (`normalized_coefficient_le_moved_conditional_means`). -/
theorem original_quartic_coefficient_sq_le {n : ℕ} (hn : 2^95 < n)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ j, CoefficientArray j n)
    (hrep : IsLayeredNormalizedRepresentation 5 F a)
    {ε : ℝ} (hpr : IsPseudoRandomPerm 5 ε F) (S T : OrderedTuple 4 n) :
    a 4 S T^2 ≤ (2 : ℝ)^52*ε := by
  classical
  have hn1 : (1 : ℝ) ≤ n := by norm_num at hn; exact_mod_cast (show 1 ≤ n by omega)
  have h := normalized_coefficient_le_moved_conditional_means (by decide : 1 ≤ 4)
    ((by norm_num : (2 : ℕ)^76 ≤ 2^95).trans_lt hn) (a 4) (hrep.1 4) S T
  have hterm (σ : Equiv.Perm (Fin 4)) :
      permConditionalMeanArray 4 n (coefficientRepresentation (a 4)) S (orderedTupleReindex σ T)^2 /
        (n : ℝ)^σ.supportFinset.card ≤ (2 : ℝ)^52*ε := by
    have hden : (1 : ℝ) ≤ (n : ℝ)^σ.supportFinset.card := one_le_pow₀ hn1
    exact (div_le_self (sq_nonneg _) hden).trans
      (original_quartic_four_prefix_mean_sq_le hn F a hrep hpr S (orderedTupleReindex σ T))
  have hsum := sum_le_sum (fun σ (hσ : σ ∈ (univ : Finset (Equiv.Perm (Fin 4)))) => hterm σ)
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_perm,Fintype.card_fin] at hsum
  norm_num at h hsum
  have hε : 0 ≤ ε := by
    have ht := original_quartic_four_prefix_mean_sq_le hn F a hrep hpr S T
    nlinarith only [ht,sq_nonneg (permConditionalMeanArray 4 n (coefficientRepresentation (a 4)) S T)]
  linarith only [h,hsum,hε]

/-- If `k ≤ n - s` and every squared coefficient of the normalized array `a` of degree `h + k` is at
most `η`, the squared mean over `S_{n-s}` of the `h`-head part
`coefficientPrefixPart (h := h) (k := k) a R V` is at most
`(C(h+k, h) / (n-s)^{(k)})² · s^(2h+4k) · η`, with `(n-s)^{(k)} = (n-s).descFactorial k`. By
normalization the tail sums over the complement of the prefix are sums over the prefix
(`normalized_tail_sum_complements`), and Cauchy–Schwarz bounds the result. -/
theorem normalized_prefixPart_mean_sq_le {h k s n : ℕ} (hn : k ≤ n-s)
    (a : CoefficientArray (h+k) n) (ha : IsNormalizedArray (h+k) a)
    (R V : OrderedTuple s n) {η : ℝ}
    (hcoef : ∀ S T : Fin (h+k) → Fin n, rawCoefficient a S T^2 ≤ η) :
    ((∑ π : Equiv.Perm (Fin (n-s)),
      coefficientRepresentation (coefficientPrefixPart (h := h) (k := k) a R V) π) /
        (Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ))^2 ≤
      (((h+k).choose h : ℝ)/((n-s).descFactorial k : ℝ))^2*(s : ℝ)^(2*h+4*k)*η := by
  classical
  rw [normalized_prefixPart_mean hn a ha R V,mul_pow]
  have hbnd := normalized_matching_head_tail_sum_sq_le a ha R V hcoef
  have hnorm (I : Fin h → Fin s) := normalized_tail_sum_complements a ha
    (fun r => R.val (I r)) (fun r => V.val (I r)) R V
  simp_rw [hnorm] at hbnd
  calc
    _ ≤ (((h+k).choose h : ℝ)/((n-s).descFactorial k : ℝ))^2*((s : ℝ)^(2*h+4*k)*η) :=
      mul_le_mul_of_nonneg_left hbnd (sq_nonneg _)
    _ = _ := by ring

/-- For `h + k = 4`, `k ≥ 1`, `s ≤ 5` and `m ≥ 10^7`,
`(C(h+k, h) / m^{(k)})² · s^(2h+4k) ≤ 1`, where `m^{(k)} = m.descFactorial k`. -/
theorem quartic_scalar_factor_le {h k s m : ℕ} (hd : h+k=4) (hk : 1 ≤ k)
    (hs : s ≤ 5) (hm : 10000000 ≤ m) :
    (((h+k).choose h : ℝ)/(m.descFactorial k : ℝ))^2*(s : ℝ)^(2*h+4*k) ≤ 1 := by
  have hh : h ≤ 4 := by omega
  have hk4 : k ≤ 4 := by omega
  have hchoose : (h+k).choose h ≤ 6 := by
    rw [hd]
    interval_cases h <;> decide
  have hpow : s^(h+2*k) ≤ 5^8 :=
    (Nat.pow_le_pow_left hs _).trans (Nat.pow_le_pow_right (by decide : 1 ≤ 5) (by omega))
  have hnat : (h+k).choose h*s^(h+2*k) ≤ m.descFactorial k := by
    calc
      _ ≤ 6*5^8 := Nat.mul_le_mul hchoose hpow
      _ ≤ m+1-k := by norm_num; omega
      _ ≤ (m+1-k)^k := le_self_pow (by omega : 1 ≤ m+1-k) (by omega : k ≠ 0)
      _ ≤ _ := Nat.pow_sub_le_descFactorial m k
  have hD : 0 < (m.descFactorial k : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (show k ≤ m by omega)
  have hC : ((h+k).choose h : ℝ)*(s : ℝ)^(h+2*k) ≤ (m.descFactorial k : ℝ) := by
    exact_mod_cast hnat
  have hratio : ((h+k).choose h : ℝ)*(s : ℝ)^(h+2*k)/(m.descFactorial k : ℝ) ≤ 1 :=
    (div_le_one hD).mpr hC
  have hnonneg : 0 ≤ ((h+k).choose h : ℝ)*(s : ℝ)^(h+2*k)/(m.descFactorial k : ℝ) := by positivity
  have heq : (((h+k).choose h : ℝ)/(m.descFactorial k : ℝ))^2*(s : ℝ)^(2*h+4*k) =
      (((h+k).choose h : ℝ)*(s : ℝ)^(h+2*k)/(m.descFactorial k : ℝ))^2 := by
    rw [show 2*h+4*k=(h+2*k)*2 by omega,pow_mul]
    ring
  rw [heq]
  nlinarith only [hratio,hnonneg]

/-- If `s ≤ 5`, `n - s ≥ 10^7` and every squared coefficient of the normalized degree-4 array `a` is
at most `η`, the squared mean over `S_{n-s}` of the restriction of `F_a` to the fiber `π(R) = V` is
at most `5(s^8 + 4) η`. The restriction is the sum of the five fixed-head parts with `h = 0, …, 4`
heads, bounded by `normalized_prefixPart_mean_sq_le` and `quartic_scalar_factor_le`. -/
theorem normalized_quartic_prefix_mean_sq_le {s n : ℕ} (hs : s ≤ 5) (hn : 10000000 ≤ n-s)
    (a : CoefficientArray 4 n) (ha : IsNormalizedArray 4 a)
    (R V : OrderedTuple s n) {η : ℝ} (hη : 0 ≤ η)
    (hcoef : ∀ S T : Fin 4 → Fin n, rawCoefficient a S T^2 ≤ η) :
    ((∑ π : Equiv.Perm (Fin (n-s)), coefficientRepresentation a (prefixExtendPermutation R V π)) /
      (Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ))^2 ≤ 5*((s : ℝ)^8+4)*η := by
  classical
  let M : ℝ := Fintype.card (Equiv.Perm (Fin (n-s)))
  let μ (h k : ℕ) (b : CoefficientArray (h+k) n) : ℝ :=
    (∑ π : Equiv.Perm (Fin (n-s)),
      coefficientRepresentation (coefficientPrefixPart (h := h) (k := k) b R V) π)/M
  have hpart {h k : ℕ} (hd : h+k=4) (hk : 1 ≤ k)
      (b : CoefficientArray (h+k) n) (hb : IsNormalizedArray (h+k) b)
      (hbc : ∀ S T, rawCoefficient b S T^2 ≤ η) : μ h k b^2 ≤ η := by
    have hbnd := normalized_prefixPart_mean_sq_le (by omega : k ≤ n-s) (h := h) (k := k) b hb R V hbc
    have hf := quartic_scalar_factor_le hd hk hs hn
    change μ h k b^2 ≤ _ at hbnd
    calc
      _ ≤ _ := hbnd
      _ = ((((h+k).choose h : ℝ)/((n-s).descFactorial k : ℝ))^2*(s : ℝ)^(2*h+4*k))*η := by ring
      _ ≤ 1*η := mul_le_mul_of_nonneg_right hf hη
      _ = _ := one_mul η
  have h0 : μ 0 4 a^2 ≤ η := hpart (h := 0) (k := 4) rfl (by decide) a ha hcoef
  have h1 : μ 1 3 a^2 ≤ η := hpart (h := 1) (k := 3) rfl (by decide) a ha hcoef
  have h2 : μ 2 2 a^2 ≤ η := hpart (h := 2) (k := 2) rfl (by decide) a ha hcoef
  have h3 : μ 3 1 a^2 ≤ η := hpart (h := 3) (k := 1) rfl (by decide) a ha hcoef
  have h4 : μ 4 0 a^2 ≤ (s : ℝ)^8*η := by
    have h := normalized_prefixPart_mean_sq_le (by omega : 0 ≤ n-s) (h := 4) (k := 0) a ha R V hcoef
    simpa only [Nat.descFactorial_zero,Nat.choose_self,Nat.cast_one,div_one,one_pow,
      one_mul,show 2*4+4*0=8 by decide,μ,M] using h
  have hfull : (∑ π : Equiv.Perm (Fin (n-s)), coefficientRepresentation a (prefixExtendPermutation R V π))/M =
      μ 0 4 a+μ 1 3 a+μ 2 2 a+μ 3 1 a+μ 4 0 a := by
    simp_rw [quartic_prefix_restriction_eq a ha.coordinateSymmetric R V,
      ← quartic_zero_head_eq_avoidance a R V]
    simp only [sum_add_distrib,add_div,μ]
  change (_/M)^2 ≤ _
  rw [hfull]
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin 5)))
    (f := ![μ 0 4 a,μ 1 3 a,μ 2 2 a,μ 3 1 a,μ 4 0 a])
  norm_num [Fin.sum_univ_succ] at hcs
  nlinarith only [hcs,h0,h1,h2,h3,h4]



end
end Slice.SymmetricGroup
