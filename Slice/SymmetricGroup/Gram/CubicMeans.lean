import Slice.SymmetricGroup.Gram.CubicFull

/-!
# Conditional means and coefficients of the cubic layer

Let `F` on `S_n` be `ε`-pseudo-random of degree `≤ d` with layered normalized representation `a`
(Definition 6.1 of Filmus–Kindler–Lifshitz–Minzer, *Hypercontractivity on the symmetric group*),
`2^(19d) < n`. This file bounds the cubic layer `a 3` coefficientwise and through its conditional
means:

* `original_cubic_three_prefix_mean_sq_le`: every conditional mean of the cubic layer at three
  fixed pairs has square at most `2²⁹ ε`;
* `original_cubic_coefficient_sq_le`: every coefficient `a 3 S T` has square at most `2²⁹ ε`,
  recovered from those means by `normalized_coefficient_le_moved_conditional_means`;
* `normalized_cubic_prefix_mean`: the exact conditional mean of a normalized cubic at any prefix,
  in which the normalizing relations turn every sum over free coordinates into a sum over prefix
  coordinates (`normalized_tail_sum_complements`);
* `original_cubic_four_prefix_mean_sq_le`: for `d = 4` and `2^76 < n`, the conditional mean of the
  cubic layer at four fixed pairs has square at most `2⁴⁴ ε`.
-/

namespace Slice.SymmetricGroup
open Finset AnalyticContraction
open scoped BigOperators
noncomputable section

/-- If `f` sums to zero along each coordinate, its sum over `k`-tuples of coordinates outside `R`
equals `(-1)^k` times its sum over `k`-tuples of coordinates of `R`. -/
theorem sum_complement_tuple_eq_sign_prefix {s k n : ℕ} (R : OrderedTuple s n)
    (f : (Fin k → Fin n) → ℝ)
    (hz : ∀ (r : Fin k) (S : Fin k → Fin n), ∑ x : Fin n, f (Function.update S r x)=0) :
    (∑ S : Fin k → Fin (n-s), f (fun r => orderedTupleEmbeddingComplement ⟨R.val,R.property⟩ (S r))) =
      (-1 : ℝ)^k*∑ S : Fin k → Fin s, f (fun r => R.val (S r)) := by
  classical
  let p : Fin n → Prop := fun x => x∈univ.image R.val
  let E : Fin s ≃ {x : Fin n // p x} := Equiv.ofBijective
    (fun i => ⟨R.val i,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩)
    ⟨(fun i j h => R.property (congrArg Subtype.val h)),by
      rintro ⟨x,hx⟩
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact ⟨i,rfl⟩⟩
  have h := ForMathlib.sum_tuple_compl p k f hz
  have hout := (Equiv.piCongrRight (fun _ : Fin k => orderedTupleComplementEquiv R)).sum_comp
    (fun S : Fin k → {x : Fin n // ¬p x} => f (fun r => (S r).val))
  have hin := (Equiv.piCongrRight (fun _ : Fin k => E)).sum_comp
    (fun S : Fin k → {x : Fin n // p x} => f (fun r => (S r).val))
  calc
    _ = ∑ S : Fin k → {x : Fin n // ¬p x}, f (fun r => (S r).val) := hout
    _ = (-1 : ℝ)^k*∑ S : Fin k → {x : Fin n // p x}, f (fun r => (S r).val) := h
    _ = _ := congrArg (fun x : ℝ => (-1)^k*x) hin.symm

/-- For a normalized array, summing `k` tail coordinates over the complements of `R` and `V` gives
the same result as summing them over the coordinates of `R` and `V`: the two signs `(-1)^k` cancel.
-/
theorem normalized_tail_sum_complements {h k s n : ℕ}
    (a : CoefficientArray (h+k) n) (ha : IsNormalizedArray (h+k) a)
    (X Y : Fin h → Fin n) (R V : OrderedTuple s n) :
    (∑ S : Fin k → Fin (n-s), ∑ T : Fin k → Fin (n-s), rawCoefficient a
      (Fin.append X (fun r => orderedTupleEmbeddingComplement ⟨R.val,R.property⟩ (S r)))
      (Fin.append Y (fun r => orderedTupleEmbeddingComplement ⟨V.val,V.property⟩ (T r)))) =
    ∑ S : Fin k → Fin s, ∑ T : Fin k → Fin s, rawCoefficient a
      (Fin.append X (fun r => R.val (S r))) (Fin.append Y (fun r => V.val (T r))) := by
  classical
  have hupdate (H : Fin h → Fin n) (S : Fin k → Fin n) (r : Fin k) (x : Fin n) :
      Fin.append H (Function.update S r x)=
        Function.update (Fin.append H S : Fin (h+k) → Fin n) (Fin.natAdd h r) x := by
    funext q
    refine Fin.addCases (fun i => ?_) (fun j => ?_) q
    · have hne : Fin.castAdd k i ≠ Fin.natAdd h r := by
        intro heq
        have hv := congrArg (fun q : Fin (h+k) => q.val) heq
        simp only [Fin.val_castAdd,Fin.val_natAdd] at hv
        have hi := i.isLt
        omega
      simp [Function.update,hne]
    · by_cases hj : j=r <;> simp [Function.update,hj]
  have hzSource (d : ℕ) (b : CoefficientArray d n) (hb : IsNormalizedArray d b)
      (r : Fin d) (S T : Fin d → Fin n) : (∑ x : Fin n, rawCoefficient b (Function.update S r x) T)=0 := by
    cases d with
    | zero => exact Fin.elim0 r
    | succ d => exact sum_rawCoefficient_source_update b hb.source r S T
  have hzTarget (d : ℕ) (b : CoefficientArray d n) (hb : IsNormalizedArray d b)
      (r : Fin d) (S T : Fin d → Fin n) : (∑ x : Fin n, rawCoefficient b S (Function.update T r x))=0 := by
    cases d with
    | zero => exact Fin.elim0 r
    | succ d => exact sum_rawCoefficient_target_update b hb.target r S T
  have hsource (T : Fin (h+k) → Fin n) (r : Fin k) (S : Fin k → Fin n) :
      (∑ x : Fin n, rawCoefficient a (Fin.append X (Function.update S r x)) T)=0 := by
    simp_rw [hupdate]
    exact hzSource (h+k) a ha (Fin.natAdd h r) (Fin.append X S) T
  have htarget (S : Fin (h+k) → Fin n) (r : Fin k) (T : Fin k → Fin n) :
      (∑ x : Fin n, rawCoefficient a S (Fin.append Y (Function.update T r x)))=0 := by
    simp_rw [hupdate]
    exact hzTarget (h+k) a ha (Fin.natAdd h r) S (Fin.append Y T)
  have hs (T : Fin k → Fin (n-s)) := sum_complement_tuple_eq_sign_prefix R
    (fun S : Fin k → Fin n => rawCoefficient a (Fin.append X S)
      (Fin.append Y (fun r => orderedTupleEmbeddingComplement ⟨V.val,V.property⟩ (T r))))
    (hsource _)
  have ht (S : Fin k → Fin s) := sum_complement_tuple_eq_sign_prefix V
    (fun T : Fin k → Fin n => rawCoefficient a (Fin.append X (fun r => R.val (S r))) (Fin.append Y T))
    (htarget _)
  rw [sum_comm]
  simp_rw [hs]
  rw [← mul_sum,sum_comm]
  simp_rw [ht]
  rw [← mul_sum,← mul_assoc,← mul_pow]
  norm_num

/-- For `3 ≤ d`, `2^(19d) < n` and `ε`-pseudo-random `F`, the sum of all layers of degree `≥ 3` has
conditional second moment at most `2²⁹ ε` on every fiber with three fixed pairs. -/
theorem original_ge_three_three_prefix_sum_sq_le {d n : ℕ} (hd : 3 ≤ d) (hn : 2^(19*d) < n)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ j, CoefficientArray j n)
    (hrep : IsLayeredNormalizedRepresentation d F a)
    {ε : ℝ} (hpr : IsPseudoRandomPerm d ε F) (R V : OrderedTuple 3 n) :
    (∑ π : Equiv.Perm (Fin (n-3)),
      (∑ j ∈ range (d-2), coefficientRepresentation (a (j+3)) (prefixExtendPermutation R V π))^2) /
      (Fintype.card (Equiv.Perm (Fin (n-3))) : ℝ) ≤ (2 : ℝ)^29*ε := by
  classical
  have hn3 : 2^57 < n := (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left 19 hd)).trans_lt hn
  have hlarge : 100000000 ≤ n := by norm_num at hn3; omega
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
    simpa [permCondSq,N] using permCondSq_le_of_pseudoRandomPerm (by omega : 0 ≤ d) (by omega : d ≤ n) hpr R0 R0
  have hε : 0 ≤ ε := (by positivity : 0 ≤ (∑ π : Equiv.Perm (Fin n), F π^2)/N).trans hglobal
  have hc2 : c^2 ≤ ε := by
    have h := div_le_div_of_nonneg_right (layer_secondMoment_le (by omega : 0 ≤ d) F a hrep) hN.le
    simp only [hc,sum_const,card_univ,nsmul_eq_mul] at h
    change N*c^2/N ≤ _ at h
    rw [mul_div_cancel_left₀ _ hN.ne'] at h
    exact h.trans hglobal
  have hlin : IsPseudoRandomPerm 1 (18*ε) (coefficientRepresentation (a 1)) := by
    intro P Q
    exact original_layer_singleton_prefix_le (by omega : 1 ≤ d) hfour (by omega : 1 ≤ d) le_rfl F a hrep hpr P Q
  have hlinear := permCondSq_linear_amplified (by decide : 1 ≤ 3) (by omega : 2*3 ≤ n)
    (coefficientRepresentation_mem_permDegreeLE (a 1)) hlin R V
  norm_num at hlinear
  have hquad : IsPseudoRandomPerm 2 (32768*ε) (coefficientRepresentation (a 2)) :=
    fun P Q => original_quadratic_two_prefix_le (by omega : 2 ≤ d) hn F a hrep hpr P Q
  have hquadratic := permCondSq_quadratic_three_amplified (by omega : 6 ≤ n)
    (coefficientRepresentation_mem_permDegreeLE (a 2)) hquad R V
  have hF (π : Equiv.Perm (Fin n)) : F π=c+coefficientRepresentation (a 1) π+
      coefficientRepresentation (a 2) π+
        ∑ j ∈ range (d-2), coefficientRepresentation (a (j+3)) π := by
    have h := congrFun hrep.2 π
    simp only [Finset.sum_apply] at h
    rw [show d+1=3+(d-2) by omega,sum_range_add] at h
    simp only [sum_range_succ,sum_range_zero,zero_add,hc] at h
    have heq (j : ℕ) : coefficientRepresentation (a (3+j)) π = coefficientRepresentation (a (j+3)) π := by rw [Nat.add_comm 3 j]
    simp_rw [heq] at h
    exact h
  let J : Equiv.Perm (Fin (n-3)) → ℝ := fun π => F (prefixExtendPermutation R V π)-c-
    coefficientRepresentation (a 1) (prefixExtendPermutation R V π)-coefficientRepresentation (a 2) (prefixExtendPermutation R V π)
  have hpoint (π : Equiv.Perm (Fin (n-3))) : J π^2 ≤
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
  have hsum := sum_le_sum (fun π (hπ : π ∈ (univ : Finset (Equiv.Perm (Fin (n-3))))) => hpoint π)
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at hsum
  have hdiv := div_le_div_of_nonneg_right hsum hM.le
  have hsmall := permCondSq_le_of_pseudoRandomPerm (by omega : 3 ≤ d) (by omega : d ≤ n) hpr R V
  rw [permCondSq_eq_prefix_complement_mean] at hsmall hlinear hquadratic
  have hJsq : (∑ π : Equiv.Perm (Fin (n-3)), J π^2)/M ≤ (2 : ℝ)^29*ε := by
    change _/M ≤ (4*(∑ π, F (prefixExtendPermutation R V π)^2)+4*(M*c^2)+
      4*(∑ π, coefficientRepresentation (a 1) (prefixExtendPermutation R V π)^2)+
      4*(∑ π, coefficientRepresentation (a 2) (prefixExtendPermutation R V π)^2))/M at hdiv
    have hform (x y z : ℝ) : (4*x+4*(M*c^2)+4*y+4*z)/M =
        4*(x/M)+4*c^2+4*(y/M)+4*(z/M) := by field_simp
    rw [hform] at hdiv
    change _/M ≤ _ at hsmall hlinear hquadratic
    norm_num
    linarith only [hdiv,hsmall,hlinear,hquadratic,hc2,hε]
  have hJ (π : Equiv.Perm (Fin (n-3))) : J π =
      ∑ j ∈ range (d-2), coefficientRepresentation (a (j+3)) (prefixExtendPermutation R V π) := by
    have h := hF (prefixExtendPermutation R V π)
    dsimp only [J]
    linarith only [h]
  simpa only [hJ] using hJsq

/-- The case `d = 4` of `original_ge_three_three_prefix_sum_sq_le`. -/
theorem original_cubic_quartic_three_prefix_sum_sq_le {n : ℕ} (hn : 2^76 < n)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ j, CoefficientArray j n)
    (hrep : IsLayeredNormalizedRepresentation 4 F a)
    {ε : ℝ} (hpr : IsPseudoRandomPerm 4 ε F) (R V : OrderedTuple 3 n) :
    (∑ π : Equiv.Perm (Fin (n-3)),
      (coefficientRepresentation (a 3) (prefixExtendPermutation R V π)+
        coefficientRepresentation (a 4) (prefixExtendPermutation R V π))^2) /
      (Fintype.card (Equiv.Perm (Fin (n-3))) : ℝ) ≤ (2 : ℝ)^29*ε := by
  simpa only [show (4 : ℕ)-2=2 by decide,sum_range_succ,sum_range_zero,zero_add]
    using original_ge_three_three_prefix_sum_sq_le (by decide : 3 ≤ 4) hn F a hrep hpr R V

/-- For `3 ≤ d`, `2^(19d) < n` and `ε`-pseudo-random `F`, every conditional mean of the cubic layer
at three fixed pairs has square at most `2²⁹ ε`. Layers of degree `≥ 4` have zero conditional mean
on such fibers, so this mean is that of the sum of all layers of degree `≥ 3`, and Cauchy–Schwarz
applies `original_ge_three_three_prefix_sum_sq_le`. -/
theorem original_cubic_three_prefix_mean_sq_le {d n : ℕ} (hd : 3 ≤ d) (hn : 2^(19*d) < n)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ j, CoefficientArray j n)
    (hrep : IsLayeredNormalizedRepresentation d F a)
    {ε : ℝ} (hpr : IsPseudoRandomPerm d ε F) (R V : OrderedTuple 3 n) :
    permConditionalMeanArray 3 n (coefficientRepresentation (a 3)) R V^2 ≤ (2 : ℝ)^29*ε := by
  classical
  let M : ℝ := Fintype.card (Equiv.Perm (Fin (n-3)))
  let J : Equiv.Perm (Fin (n-3)) → ℝ := fun π =>
    ∑ j ∈ range (d-2), coefficientRepresentation (a (j+3)) (prefixExtendPermutation R V π)
  have hM : 0 < M := by dsimp [M]; positivity
  have hJsq := original_ge_three_three_prefix_sum_sq_le hd hn F a hrep hpr R V
  change (∑ π : Equiv.Perm (Fin (n-3)), J π^2)/M ≤ _ at hJsq
  have hzero (j : ℕ) : (∑ π : Equiv.Perm (Fin (n-3)),
      coefficientRepresentation (a (j+4)) (prefixExtendPermutation R V π))=0 := by
    have h := normalized_conditional_sum_eq_zero (by omega : 3<j+4) (a (j+4)) (hrep.1 (j+4)) R V
    have ht : (∑ π ∈ univ.filter (fun π : Equiv.Perm (Fin n) => ∀ i, π (R.val i)=V.val i), coefficientRepresentation (a (j+4)) π) =
        ∑ π : permConstraintFiber R V, coefficientRepresentation (a (j+4)) π.val :=
      sum_subtype (p := fun π : Equiv.Perm (Fin n) => ∀ i, π (R.val i)=V.val i)
        (univ.filter (fun π : Equiv.Perm (Fin n) => ∀ i, π (R.val i)=V.val i)) (by intro π; simp)
        (coefficientRepresentation (a (j+4)))
    rw [ht,sum_prefixPermutationEquiv] at h
    exact h
  have hmean : (∑ π : Equiv.Perm (Fin (n-3)), coefficientRepresentation (a 3) (prefixExtendPermutation R V π))=∑ π, J π := by
    dsimp only [J]
    rw [show d-2=1+(d-3) by omega]
    simp only [sum_range_add,sum_range_one]
    rw [sum_add_distrib]
    have hz : (∑ π : Equiv.Perm (Fin (n-3)), ∑ j ∈ range (d-3),
        coefficientRepresentation (a (1+j+3)) (prefixExtendPermutation R V π))=0 := by
      rw [sum_comm]
      apply sum_eq_zero
      intro j hj
      have he : 1+j+3=j+4 := by omega
      rw [he]
      exact hzero j
    rw [hz,add_zero]
  rw [permConditionalMeanArray_eq_prefix_mean,hmean]
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Equiv.Perm (Fin (n-3))))) (f := J)
  change (∑ π, J π)^2 ≤ M*(∑ π, J π^2) at hcs
  have hclear := (div_le_iff₀ hM).mp hJsq
  rw [div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos hM)).mpr
  nlinarith only [hcs,mul_le_mul_of_nonneg_left hclear hM.le]

/-- For `3 ≤ d`, `2^(19d) < n` and `ε`-pseudo-random `F`, every cubic coefficient satisfies
`(a 3 S T)² ≤ 2²⁹ ε`. -/
theorem original_cubic_coefficient_sq_le {d n : ℕ} (hd : 3 ≤ d) (hn : 2^(19*d) < n)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ j, CoefficientArray j n)
    (hrep : IsLayeredNormalizedRepresentation d F a)
    {ε : ℝ} (hpr : IsPseudoRandomPerm d ε F) (S T : OrderedTuple 3 n) :
    a 3 S T^2 ≤ (2 : ℝ)^29*ε := by
  classical
  have hnpos : 0 < 2^(19*d) := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have h := normalized_coefficient_le_moved_conditional_means (by decide : 1 ≤ 3)
    (by exact (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left 19 hd)).trans_lt hn : 2^(19*3) < n) (a 3) (hrep.1 3) S T
  have hterm (σ : Equiv.Perm (Fin 3)) :
      permConditionalMeanArray 3 n (coefficientRepresentation (a 3)) S (orderedTupleReindex σ T)^2 /
        (n : ℝ)^σ.supportFinset.card ≤ (2 : ℝ)^29*ε := by
    have hden : (1 : ℝ) ≤ (n : ℝ)^σ.supportFinset.card := one_le_pow₀ hn1
    have hmean := original_cubic_three_prefix_mean_sq_le hd hn F a hrep hpr S (orderedTupleReindex σ T)
    exact (div_le_self (sq_nonneg _) hden).trans hmean
  have hsum := sum_le_sum (fun σ (hσ : σ ∈ (univ : Finset (Equiv.Perm (Fin 3)))) => hterm σ)
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_perm,Fintype.card_fin] at hsum
  norm_num at h hsum
  have hε : 0 ≤ ε := by
    have ht := original_cubic_three_prefix_mean_sq_le hd hn F a hrep hpr S T
    nlinarith only [ht,sq_nonneg (permConditionalMeanArray 3 n (coefficientRepresentation (a 3)) S T)]
  linarith only [h,hsum,hε]

/-- If every raw coefficient of a normalized array satisfies `rawCoefficient a S T² ≤ η`, the sum of
coefficients with a matched head `(R ∘ I, V ∘ I)` and both tails ranging over the complements of
`R` and `V` has square at most `s^(2h+4k) η`. -/
theorem normalized_matching_head_tail_sum_sq_le {h k s n : ℕ}
    (a : CoefficientArray (h+k) n) (ha : IsNormalizedArray (h+k) a)
    (R V : OrderedTuple s n) {η : ℝ}
    (hcoef : ∀ S T : Fin (h+k) → Fin n, rawCoefficient a S T^2 ≤ η) :
    (∑ I : Fin h → Fin s, ∑ S : Fin k → Fin (n-s), ∑ T : Fin k → Fin (n-s), rawCoefficient a
      (Fin.append (fun r => R.val (I r)) (fun r => orderedTupleEmbeddingComplement ⟨R.val,R.property⟩ (S r)))
      (Fin.append (fun r => V.val (I r)) (fun r => orderedTupleEmbeddingComplement ⟨V.val,V.property⟩ (T r))))^2 ≤
      (s : ℝ)^(2*h+4*k)*η := by
  classical
  have hnorm (I : Fin h → Fin s) := normalized_tail_sum_complements a ha
    (fun r => R.val (I r)) (fun r => V.val (I r)) R V
  simp_rw [hnorm]
  let Z := (Fin h → Fin s) × (Fin k → Fin s) × (Fin k → Fin s)
  let f : Z → ℝ := fun z => rawCoefficient a
    (Fin.append (fun r => R.val (z.1 r)) (fun r => R.val (z.2.1 r)))
    (Fin.append (fun r => V.val (z.1 r)) (fun r => V.val (z.2.2 r)))
  let C : ℝ := Fintype.card Z
  have hcard : C=(s : ℝ)^(h+2*k) := by
    simp only [C,Z,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow]
    ring
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset Z) f (fun _ => (1 : ℝ))
  simp only [mul_one,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at hcs
  have hsum : (∑ z : Z, f z^2) ≤ C*η := by
    have h := sum_le_sum (fun z (hz : z ∈ (univ : Finset Z)) => hcoef
      (Fin.append (fun r => R.val (z.1 r)) (fun r => R.val (z.2.1 r)))
      (Fin.append (fun r => V.val (z.1 r)) (fun r => V.val (z.2.2 r))))
    simpa only [sum_const,card_univ,nsmul_eq_mul,C,f] using h
  have hbound : (∑ z : Z, f z)^2 ≤ (s : ℝ)^(2*h+4*k)*η := by
    calc
      _ ≤ (∑ z : Z, f z^2)*C := hcs
      _ ≤ (C*η)*C := mul_le_mul_of_nonneg_right hsum (by dsimp [C]; positivity)
      _ = _ := by rw [hcard]; ring
  simpa only [Z,f,Fintype.sum_prod_type] using hbound

/-- The mean of `coefficientRepresentation a` over `S_n` is `∑_{S,T} a S T / (n)_d`. -/
theorem coefficientRepresentation_mean_eq_sum_div_descFactorial {d n : ℕ} (hn : d ≤ n)
    (a : CoefficientArray d n) :
    (∑ π : Equiv.Perm (Fin n), coefficientRepresentation a π)/(Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
      (∑ S : OrderedTuple d n, ∑ T : OrderedTuple d n, a S T)/(n.descFactorial d : ℝ) := by
  classical
  rw [coefficientRepresentation_sum]
  have hf : (Nat.factorial n : ℝ)=(Nat.factorial (n-d) : ℝ)*(n.descFactorial d : ℝ) := by
    exact_mod_cast (Nat.factorial_mul_descFactorial hn).symm
  simp only [Fintype.card_perm,Fintype.card_fin]
  rw [hf]
  have hD : (n.descFactorial d : ℝ) ≠ 0 := by exact_mod_cast (Nat.descFactorial_pos.mpr hn).ne'
  field_simp

/-- The conditional mean of a normalized cubic on the fiber `π(R) = V`, for `3 ≤ n - s`: the fixed
part `cubicFixedPart a R V` plus the sums with two, one and no matched prefix coordinates, weighted
by `3/(n-s)`, `3/(n-s)_2` and `1/(n-s)_3`. -/
theorem normalized_cubic_prefix_mean {s n : ℕ} (hn : 3 ≤ n-s)
    (a : CoefficientArray 3 n) (ha : IsNormalizedArray 3 a) (R V : OrderedTuple s n) :
    ((∑ π : Equiv.Perm (Fin (n-s)), coefficientRepresentation a (prefixExtendPermutation R V π)) /
      (Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ)) =
      cubicFixedPart a R V+
      (3/((n-s : ℕ) : ℝ))*(∑ I : Fin 2 → Fin s, ∑ S : Fin 1 → Fin s, ∑ T : Fin 1 → Fin s,
        rawCoefficient a (Fin.append (fun r => R.val (I r)) (fun r => R.val (S r)))
          (Fin.append (fun r => V.val (I r)) (fun r => V.val (T r))))+
      (3/((n-s).descFactorial 2 : ℝ))*(∑ I : Fin 1 → Fin s, ∑ S : Fin 2 → Fin s, ∑ T : Fin 2 → Fin s,
        rawCoefficient a (Fin.append (fun r => R.val (I r)) (fun r => R.val (S r)))
          (Fin.append (fun r => V.val (I r)) (fun r => V.val (T r))))+
      (1/((n-s).descFactorial 3 : ℝ))*(∑ S : Fin 3 → Fin s, ∑ T : Fin 3 → Fin s,
        rawCoefficient a (fun r => R.val (S r)) (fun r => V.val (T r))) := by
  classical
  let m := n-s
  let N : ℝ := Fintype.card (Equiv.Perm (Fin m))
  let A := coefficientAvoidance a R V
  let C := cubicContainingQuadratic a R V
  let B := cubicContainingLinearMatrix a R V
  have hN : 0 < N := by dsimp [N]; positivity
  have hrawsum {d : ℕ} (b : CoefficientArray d m) :
      (∑ S : OrderedTuple d m, ∑ T : OrderedTuple d m, b S T)=
        ∑ S : Fin d → Fin m, ∑ T : Fin d → Fin m, rawCoefficient b S T := by
    have h := raw_coefficient_pair_sum b (fun _ _ => (1 : ℝ))
    simpa only [mul_one] using h
  have hexpand1 {α : Type} [Fintype α] (f : (Fin 1 → α) → ℝ) :
      (∑ I : Fin 1 → α, f I)=∑ i : α, f (fun _ => i) := by
    let E : (Fin 1 → α) ≃ α :=
      { toFun := fun I => I 0
        invFun := fun i _ => i
        left_inv := by intro I; funext q; fin_cases q; rfl
        right_inv := by intro i; rfl }
    exact (E.symm.sum_comp f).symm
  have hexpand2 {α : Type} [Fintype α] (f : (Fin 2 → α) → ℝ) :
      (∑ I : Fin 2 → α, f I)=∑ i : α, ∑ j : α, f ![i,j] := by
    rw [← Equiv.sum_comp (finTwoArrowEquiv α).symm]
    simp only [Fintype.sum_prod_type]
    rfl
  have hAeq : (∑ S : OrderedTuple 3 m, ∑ T : OrderedTuple 3 m, A S T)=
      ∑ S : Fin 3 → Fin s, ∑ T : Fin 3 → Fin s, rawCoefficient a
        (fun r => R.val (S r)) (fun r => V.val (T r)) := by
    dsimp only [A]
    rw [hrawsum]
    simp_rw [rawCoefficient_coefficientAvoidance]
    change (∑ S : Fin 3 → Fin m, ∑ T : Fin 3 → Fin m, rawCoefficient a
      (fun r => orderedTupleEmbeddingComplement ⟨R.val,R.property⟩ (S r))
      (fun r => orderedTupleEmbeddingComplement ⟨V.val,V.property⟩ (T r))) = _
    have h := normalized_tail_sum_complements (h := 0) (k := 3) a ha Fin.elim0 Fin.elim0 R V
    simpa only [Fin.elim0_append,Fin.cast_refl,Function.comp_id] using h
  have hCeq : (∑ S : OrderedTuple 2 m, ∑ T : OrderedTuple 2 m, C S T)=
      3*∑ I : Fin 1 → Fin s, ∑ S : Fin 2 → Fin s, ∑ T : Fin 2 → Fin s, rawCoefficient a
      (Fin.append (fun r => R.val (I r)) (fun r => R.val (S r)))
      (Fin.append (fun r => V.val (I r)) (fun r => V.val (T r))) := by
    have heq : (∑ S : OrderedTuple 2 m, ∑ T : OrderedTuple 2 m, C S T)=
        3*∑ I : Fin 1 → Fin s, ∑ S : Fin 2 → Fin m, ∑ T : Fin 2 → Fin m, rawCoefficient a
          (Fin.append (fun r => R.val (I r)) (fun r => orderedTupleEmbeddingComplement ⟨R.val,R.property⟩ (S r)))
          (Fin.append (fun r => V.val (I r)) (fun r => orderedTupleEmbeddingComplement ⟨V.val,V.property⟩ (T r))) := by
      dsimp only [C]
      rw [hrawsum,hexpand1]
      simp_rw [rawCoefficient_cubicContainingQuadratic]
      simp only [← mul_sum]
      congr 1
      conv_lhs => enter [2,S]; rw [sum_comm]
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro S hS
      apply sum_congr rfl
      intro T hT
      congr 1 <;> funext q <;> fin_cases q <;> rfl
    rw [heq]
    congr 1
    apply sum_congr rfl
    intro I hI
    exact normalized_tail_sum_complements (h := 1) (k := 2) a ha (fun r => R.val (I r)) (fun r => V.val (I r)) R V
  have hBeq : (∑ x : Fin m, ∑ y : Fin m, B x y)=
      3*∑ I : Fin 2 → Fin s, ∑ S : Fin 1 → Fin s, ∑ T : Fin 1 → Fin s, rawCoefficient a
      (Fin.append (fun r => R.val (I r)) (fun r => R.val (S r)))
      (Fin.append (fun r => V.val (I r)) (fun r => V.val (T r))) := by
    have heq : (∑ x : Fin m, ∑ y : Fin m, B x y)=
        3*∑ I : Fin 2 → Fin s, ∑ S : Fin 1 → Fin m, ∑ T : Fin 1 → Fin m, rawCoefficient a
          (Fin.append (fun r => R.val (I r)) (fun r => orderedTupleEmbeddingComplement ⟨R.val,R.property⟩ (S r)))
          (Fin.append (fun r => V.val (I r)) (fun r => orderedTupleEmbeddingComplement ⟨V.val,V.property⟩ (T r))) := by
      rw [hexpand2]
      simp_rw [hexpand1]
      dsimp only [B,cubicContainingLinearMatrix]
      simp only [← mul_sum]
      congr 1
      conv_lhs => enter [2,x]; rw [sum_comm]
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      conv_lhs => enter [2,x]; rw [sum_comm]
      rw [sum_comm]
      apply sum_congr rfl
      intro j hj
      apply sum_congr rfl
      intro x hx
      apply sum_congr rfl
      intro y hy
      congr 1 <;> funext q <;> fin_cases q <;> rfl
    rw [heq]
    congr 1
    apply sum_congr rfl
    intro I hI
    exact normalized_tail_sum_complements (h := 2) (k := 1) a ha (fun r => R.val (I r)) (fun r => V.val (I r)) R V
  have hBmeanEq : (∑ π : Equiv.Perm (Fin m), ∑ x : Fin m, B x (π x))/N =
      (∑ x : Fin m, ∑ y : Fin m, B x y)/(m : ℝ) := by
    rw [linear_permutation_sum]
    have hf : N=(m : ℝ)*(Nat.factorial (m-1) : ℝ) := by
      simp only [N,Fintype.card_perm,Fintype.card_fin]
      exact_mod_cast (Nat.mul_factorial_pred (by dsimp [m]; omega : m ≠ 0)).symm
    rw [hf]
    field_simp
  have hdecomp : (∑ π : Equiv.Perm (Fin m), coefficientRepresentation a (prefixExtendPermutation R V π))/N =
      (∑ π : Equiv.Perm (Fin m), coefficientRepresentation A π)/N+
        (∑ π : Equiv.Perm (Fin m), coefficientRepresentation C π)/N+
        (∑ π : Equiv.Perm (Fin m), ∑ x : Fin m, B x (π x))/N+cubicFixedPart a R V := by
    simp_rw [cubic_prefix_restriction_eq a ha.coordinateSymmetric R V]
    simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
    change ((∑ π : Equiv.Perm (Fin m), coefficientRepresentation A π)+
      (∑ π : Equiv.Perm (Fin m), coefficientRepresentation C π)+
      ((∑ π : Equiv.Perm (Fin m), ∑ x : Fin m, B x (π x))+N*cubicFixedPart a R V))/N=_
    field_simp
    ring
  rw [hdecomp]
  rw [coefficientRepresentation_mean_eq_sum_div_descFactorial (show 3 ≤ m from hn),
    coefficientRepresentation_mean_eq_sum_div_descFactorial (show 2 ≤ m by dsimp [m]; omega),
    hBmeanEq,hAeq,hCeq,hBeq]
  dsimp only [m]
  ring

/-- If `s⁶ + 3s⁵ + 3s⁴ + 3 ≤ n - s` and every raw coefficient of the normalized cubic `a` has square
at most `η`, its conditional mean on `π(R) = V` has square at most `4(s⁶ + 3) η`. -/
theorem normalized_cubic_prefix_mean_sq_le {s n : ℕ}
    (hn : s^6+3*s^5+3*s^4+3 ≤ n-s)
    (a : CoefficientArray 3 n) (ha : IsNormalizedArray 3 a) (R V : OrderedTuple s n)
    {η : ℝ} (hη : 0 ≤ η) (hcoef : ∀ S T : Fin 3 → Fin n, rawCoefficient a S T^2 ≤ η) :
    ((∑ π : Equiv.Perm (Fin (n-s)), coefficientRepresentation a (prefixExtendPermutation R V π)) /
      (Fintype.card (Equiv.Perm (Fin (n-s))) : ℝ))^2 ≤ 4*((s : ℝ)^6+3)*η := by
  classical
  let m := n-s
  let A : ℝ := ∑ S : Fin 3 → Fin s, ∑ T : Fin 3 → Fin s,
    rawCoefficient a (fun r => R.val (S r)) (fun r => V.val (T r))
  let B : ℝ := ∑ I : Fin 2 → Fin s, ∑ S : Fin 1 → Fin s, ∑ T : Fin 1 → Fin s,
    rawCoefficient a (Fin.append (fun r => R.val (I r)) (fun r => R.val (S r)))
      (Fin.append (fun r => V.val (I r)) (fun r => V.val (T r)))
  let C : ℝ := ∑ I : Fin 1 → Fin s, ∑ S : Fin 2 → Fin s, ∑ T : Fin 2 → Fin s,
    rawCoefficient a (Fin.append (fun r => R.val (I r)) (fun r => R.val (S r)))
      (Fin.append (fun r => V.val (I r)) (fun r => V.val (T r)))
  have hsum_bound {ι : Type} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, f i^2 ≤ η) :
      (∑ i, f i)^2 ≤ (Fintype.card ι : ℝ)^2*η := by
    have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset ι) f (fun _ => (1 : ℝ))
    have hb := sum_le_sum (fun i (hi : i ∈ (univ : Finset ι)) => hf i)
    simp only [mul_one,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at hcs hb
    have hmul := mul_le_mul_of_nonneg_right hb (by positivity : (0 : ℝ) ≤ Fintype.card ι)
    nlinarith only [hcs,hmul]
  have hA : A^2 ≤ (s : ℝ)^12*η := by
    have h := hsum_bound (fun z : (Fin 3 → Fin s) × (Fin 3 → Fin s) =>
      rawCoefficient a (fun r => R.val (z.1 r)) (fun r => V.val (z.2 r))) (fun z => hcoef _ _)
    simp only [Fintype.sum_prod_type,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow] at h
    convert h using 1
    ring
  have hB : B^2 ≤ (s : ℝ)^8*η := by
    have h := hsum_bound (fun z : (Fin 2 → Fin s) × (Fin 1 → Fin s) × (Fin 1 → Fin s) =>
      rawCoefficient a (Fin.append (fun r => R.val (z.1 r)) (fun r => R.val (z.2.1 r)))
        (Fin.append (fun r => V.val (z.1 r)) (fun r => V.val (z.2.2 r)))) (fun z => hcoef _ _)
    simp only [Fintype.sum_prod_type,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow] at h
    convert h using 1
    ring
  have hC : C^2 ≤ (s : ℝ)^10*η := by
    have h := hsum_bound (fun z : (Fin 1 → Fin s) × (Fin 2 → Fin s) × (Fin 2 → Fin s) =>
      rawCoefficient a (Fin.append (fun r => R.val (z.1 r)) (fun r => R.val (z.2.1 r)))
        (Fin.append (fun r => V.val (z.1 r)) (fun r => V.val (z.2.2 r)))) (fun z => hcoef _ _)
    simp only [Fintype.sum_prod_type,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow] at h
    convert h using 1
    ring
  have hc : cubicFixedPart a R V^2 ≤ (s : ℝ)^6*η := by
    have h := hsum_bound (fun z : Fin s × Fin s × Fin s =>
      rawCoefficient a ![R.val z.1,R.val z.2.1,R.val z.2.2] ![V.val z.1,V.val z.2.1,V.val z.2.2]) (fun z => hcoef _ _)
    simp only [Fintype.sum_prod_type,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at h
    dsimp only [cubicFixedPart]
    convert h using 1
    ring
  have hmnat : 3 ≤ m := by dsimp [m]; omega
  have hmA : (s : ℝ)^6 ≤ m := by exact_mod_cast (show s^6 ≤ m by dsimp [m]; omega)
  have hmC : 3*(s : ℝ)^5 ≤ m := by exact_mod_cast (show 3*s^5 ≤ m by dsimp [m]; omega)
  have hmB : 3*(s : ℝ)^4 ≤ m := by exact_mod_cast (show 3*s^4 ≤ m by dsimp [m]; omega)
  have hmp : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm1 : (1 : ℝ) ≤ ((m-1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m-1 by omega)
  have hm2 : (1 : ℝ) ≤ ((m-2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m-2 by omega)
  have hD2 : (m : ℝ) ≤ m.descFactorial 2 := by
    simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.sub_zero,Nat.cast_mul,mul_one]
    calc
      _ = 1*(m : ℝ) := by ring
      _ ≤ _ := by gcongr
  have hD3 : (m : ℝ) ≤ m.descFactorial 3 := by
    simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.sub_zero,Nat.cast_mul,mul_one]
    calc
      _ = 1*(1*(m : ℝ)) := by ring
      _ ≤ _ := by gcongr
  have hmeanbound (num den K : ℝ) (hK : 0 ≤ K) (hKD : K ≤ den) (hden : 0 < den)
      (hnum : num^2 ≤ K^2*η) : (num/den)^2 ≤ η := by
    rw [div_pow]
    apply (div_le_iff₀ (sq_pos_of_pos hden)).mpr
    calc
      _ ≤ K^2*η := hnum
      _ ≤ den^2*η := by gcongr
      _ = _ := by ring
  have hAmean : (A/(m.descFactorial 3 : ℝ))^2 ≤ η := by
    apply hmeanbound _ _ ((s : ℝ)^6) (by positivity) (hmA.trans hD3) (hmp.trans_le hD3)
    convert hA using 1
    ring
  have hCmean : (3*C/(m.descFactorial 2 : ℝ))^2 ≤ η := by
    apply hmeanbound _ _ (3*(s : ℝ)^5) (by positivity) (hmC.trans hD2) (hmp.trans_le hD2)
    have h := mul_le_mul_of_nonneg_left hC (by norm_num : (0 : ℝ) ≤ 9)
    convert h using 1 <;> ring
  have hBmean : (3*B/(m : ℝ))^2 ≤ η := by
    apply hmeanbound _ _ (3*(s : ℝ)^4) (by positivity) hmB hmp
    have h := mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℝ) ≤ 9)
    convert h using 1 <;> ring
  rw [normalized_cubic_prefix_mean hmnat a ha R V]
  change (cubicFixedPart a R V+(3/(m : ℝ))*B+(3/(m.descFactorial 2 : ℝ))*C+(1/(m.descFactorial 3 : ℝ))*A)^2 ≤ _
  have hfour (x y z w : ℝ) : (x+y+z+w)^2 ≤ 4*(x^2+y^2+z^2+w^2) := by
    nlinarith [sq_nonneg (x-y),sq_nonneg (x-z),sq_nonneg (x-w),sq_nonneg (y-z),sq_nonneg (y-w),sq_nonneg (z-w)]
  have hlast := hfour (cubicFixedPart a R V) (3*B/(m : ℝ)) (3*C/(m.descFactorial 2 : ℝ)) (A/(m.descFactorial 3 : ℝ))
  have heq (x y z w d e f : ℝ) : x+(3/d)*y+(3/e)*z+(1/f)*w=x+3*y/d+3*z/e+w/f := by ring
  rw [heq]
  linarith only [hlast,hAmean,hCmean,hBmean,hc]

/-- The case `s = 4` of `normalized_cubic_prefix_mean_sq_le`: for `8192 ≤ n - 4` the squared
conditional mean is at most `2¹⁵ η`. -/
theorem normalized_cubic_four_prefix_mean_sq_le {n : ℕ} (hn : 8192 ≤ n-4)
    (a : CoefficientArray 3 n) (ha : IsNormalizedArray 3 a) (R V : OrderedTuple 4 n)
    {η : ℝ} (hη : 0 ≤ η) (hcoef : ∀ S T : Fin 3 → Fin n, rawCoefficient a S T^2 ≤ η) :
    ((∑ π : Equiv.Perm (Fin (n-4)), coefficientRepresentation a (prefixExtendPermutation R V π)) /
      (Fintype.card (Equiv.Perm (Fin (n-4))) : ℝ))^2 ≤ 32768*η := by
  have h := normalized_cubic_prefix_mean_sq_le (by norm_num; omega : 4^6+3*4^5+3*4^4+3 ≤ n-4)
    a ha R V hη hcoef
  norm_num at h
  linarith only [h,hη]

/-- For `2^76 < n` and `ε`-pseudo-random `F` of degree `≤ 4`, every conditional mean of the cubic
layer at four fixed pairs has square at most `2⁴⁴ ε`, combining
`original_cubic_coefficient_sq_le` with `normalized_cubic_four_prefix_mean_sq_le`. -/
theorem original_cubic_four_prefix_mean_sq_le {n : ℕ} (hn : 2^76 < n)
    (F : Equiv.Perm (Fin n) → ℝ) (a : ∀ j, CoefficientArray j n)
    (hrep : IsLayeredNormalizedRepresentation 4 F a)
    {ε : ℝ} (hpr : IsPseudoRandomPerm 4 ε F) (R V : OrderedTuple 4 n) :
    permConditionalMeanArray 4 n (coefficientRepresentation (a 3)) R V^2 ≤ (2 : ℝ)^44*ε := by
  classical
  let R0 : OrderedTuple 0 n := ⟨Fin.elim0,by intro i; exact Fin.elim0 i⟩
  have hlarge : 8200 ≤ n := by norm_num at hn; omega
  have hglobal := permCondSq_le_of_pseudoRandomPerm (by decide : 0 ≤ 4) (by omega : 4 ≤ n) hpr R0 R0
  have hε : 0 ≤ ε := (by unfold permCondSq; positivity : 0 ≤ permCondSq F R0 R0).trans hglobal
  have hraw (S T : Fin 3 → Fin n) : rawCoefficient (a 3) S T^2 ≤ (2 : ℝ)^29*ε := by
    by_cases hS : Function.Injective S <;> by_cases hT : Function.Injective T
    · rw [rawCoefficient,dite_eq_left hS,dite_eq_left hT]
      exact original_cubic_coefficient_sq_le (by decide : 3 ≤ 4) hn F a hrep hpr ⟨S,hS⟩ ⟨T,hT⟩
    · simp only [rawCoefficient,dite_eq_left hS,dite_eq_right hT,zero_pow (by decide : 2 ≠ 0)]
      positivity
    · simp only [rawCoefficient,dite_eq_right hS,zero_pow (by decide : 2 ≠ 0)]
      positivity
    · simp only [rawCoefficient,dite_eq_right hS,zero_pow (by decide : 2 ≠ 0)]
      positivity
  have h := normalized_cubic_four_prefix_mean_sq_le (by omega : 8192 ≤ n-4)
    (a 3) (hrep.1 3) R V (by positivity : 0 ≤ (2 : ℝ)^29*ε) hraw
  rw [permConditionalMeanArray_eq_prefix_mean]
  norm_num at h ⊢
  nlinarith only [h]

end
end Slice.SymmetricGroup
