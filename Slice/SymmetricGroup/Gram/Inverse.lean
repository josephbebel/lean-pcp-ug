import Slice.SymmetricGroup.Gram.Kernel
import Mathlib.GroupTheory.Perm.Support

/-!
# Recovering coefficients from conditional means

For a normalized coefficient array `a` of degree `d` on `S_n` (Definition 6.1 of
Filmus–Kindler–Lifshitz–Minzer, *Hypercontractivity on the symmetric group*), the conditional
means of `coefficientRepresentation a` on the fibers `π(S) = σT`, `σ` ranging over reorderings of
the target tuple, are given by a kernel acting on the coefficients `a(S, σT)`. Weighting
`σ` by `b^|supp σ|` for a small `b`, the off-diagonal part of this kernel has row sums at most `1/2`
(`matchingSubsetKernel_weighted_offdiagonal_le`), and a maximum argument over the orbit inverts it:

* `normalized_coefficient_le_weighted_conditional_means`:
  `(d!)² a(S,T)² ≤ 4 ∑_σ b^(2|supp σ|) E[f | π(S) = σT]²`;
* `normalized_coefficient_le_moved_conditional_means`: for `1 ≤ d` and `2^(19d) < n`,
  `(d!)² a(S,T)² ≤ 4 ∑_σ E[f | π(S) = σT]² / n^|supp σ|`.

The factor `n^(-|supp σ|)` matters when `σ` moves coordinates of a fixed prefix into the tail: an
unweighted inverse would lose the scale of the prefix's analytic influence.
-/

namespace Slice.SymmetricGroup
open Finset
open scoped BigOperators
noncomputable section

/-- At most `d^(2r)` permutations of `Fin d` move exactly `r` points. -/
theorem card_perms_support_size_le (d r : ℕ) :
    Fintype.card {σ : Equiv.Perm (Fin d) // σ.supportFinset.card = r} ≤ d^(2*r) := by
  classical
  let f : {σ : Equiv.Perm (Fin d) // σ.supportFinset.card = r} →
      (Fin r → Fin d) × (Fin r → Fin d) := fun σ =>
    (fun i => σ.val.supportFinset.orderEmbOfFin σ.property i,
     fun i => σ.val (σ.val.supportFinset.orderEmbOfFin σ.property i))
  have hf : Function.Injective f := by
    intro σ τ h
    have hfirst : (fun i => σ.val.supportFinset.orderEmbOfFin σ.property i) =
        (fun i => τ.val.supportFinset.orderEmbOfFin τ.property i) := congrArg Prod.fst h
    have hsecond : (fun i => σ.val (σ.val.supportFinset.orderEmbOfFin σ.property i)) =
        (fun i => τ.val (τ.val.supportFinset.orderEmbOfFin τ.property i)) := congrArg Prod.snd h
    have hsupp : σ.val.supportFinset = τ.val.supportFinset := by
      apply Finset.coe_injective
      rw [← range_orderEmbOfFin _ σ.property, ← range_orderEmbOfFin _ τ.property]
      exact congrArg Set.range hfirst
    apply Subtype.ext
    apply Equiv.ext
    intro x
    by_cases hx : x ∈ σ.val.supportFinset
    · have hr : x ∈ Set.range (σ.val.supportFinset.orderEmbOfFin σ.property) := by
        rw [range_orderEmbOfFin]
        exact hx
      obtain ⟨i, rfl⟩ := hr
      exact (congrFun hsecond i).trans (congrArg τ.val (congrFun hfirst i).symm)
    · have ht : x ∉ τ.val.supportFinset := by rwa [← hsupp]
      exact (Equiv.Perm.notMem_supportFinset_iff.mp hx).trans (Equiv.Perm.notMem_supportFinset_iff.mp ht).symm
  have hc := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, pow_mul, pow_two,
    mul_pow] using hc

/-- If `0 ≤ x` and `d² x ≤ 1/2`, then `∑_{σ ≠ 1} x^|supp σ| ≤ 2 d² x` over permutations of
`Fin d`. -/
theorem perm_support_weight_sum_le (d : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (hdx : (d : ℝ)^2*x ≤ 1/2) :
    (∑ σ : Equiv.Perm (Fin d), if σ = 1 then 0 else x^σ.supportFinset.card) ≤
      2*(d : ℝ)^2*x := by
  classical
  let t : ℝ := (d : ℝ)^2*x
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have htupper : t ≤ 1/2 := hdx
  have hfiber (r : Fin (d+1)) :
      (∑ σ ∈ (univ : Finset (Equiv.Perm (Fin d))).filter
        (fun σ => σ.supportFinset.card = r.val), if σ = 1 then 0 else x^σ.supportFinset.card) ≤
      if r.val = 0 then 0 else t^r.val := by
    by_cases hr : r.val = 0
    · rw [ite_eq_left hr]
      apply le_of_eq
      apply sum_eq_zero
      intro σ hσ
      have hs : σ = 1 := Equiv.Perm.card_supportFinset_eq_zero.mp (by
        simpa only [hr] using (mem_filter.mp hσ).2)
      simp [hs]
    · rw [ite_eq_right hr]
      have hbound :
          (∑ σ ∈ (univ : Finset (Equiv.Perm (Fin d))).filter
            (fun σ => σ.supportFinset.card = r.val), if σ = 1 then 0 else x^σ.supportFinset.card) ≤
          ((univ.filter (fun σ : Equiv.Perm (Fin d) => σ.supportFinset.card = r.val)).card : ℝ)
            *x^r.val := by
        calc
          _ ≤ ∑ σ ∈ (univ : Finset (Equiv.Perm (Fin d))).filter
              (fun σ => σ.supportFinset.card = r.val), x^r.val := by
            apply sum_le_sum
            intro σ hσ
            rw [(mem_filter.mp hσ).2]
            split_ifs
            · positivity
            · exact le_rfl
          _ = _ := by simp only [sum_const, nsmul_eq_mul]
      have hc : ((univ.filter (fun σ : Equiv.Perm (Fin d) =>
          σ.supportFinset.card = r.val)).card : ℝ) ≤ (d : ℝ)^(2*r.val) := by
        have hnat := card_perms_support_size_le d r.val
        rw [Fintype.card_subtype] at hnat
        exact_mod_cast hnat
      calc
        _ ≤ (d : ℝ)^(2*r.val)*x^r.val :=
          hbound.trans (mul_le_mul_of_nonneg_right hc (pow_nonneg hx _))
        _ = t^r.val := by dsimp only [t]; rw [mul_pow, ← pow_mul]
  have hregroup :
      (∑ σ : Equiv.Perm (Fin d), if σ = 1 then 0 else x^σ.supportFinset.card) =
        ∑ r : Fin (d+1), ∑ σ ∈ (univ : Finset (Equiv.Perm (Fin d))).filter
          (fun σ => σ.supportFinset.card = r.val), if σ = 1 then 0 else x^σ.supportFinset.card := by
    let g : Equiv.Perm (Fin d) → Fin (d+1) := fun σ =>
      ⟨σ.supportFinset.card, by have h := σ.supportFinset.card_le_univ; simp only [Fintype.card_fin] at h; omega⟩
    have h := sum_fiberwise (univ : Finset (Equiv.Perm (Fin d))) g
      (fun σ => if σ = 1 then (0 : ℝ) else x^σ.supportFinset.card)
    simpa only [g, Fin.ext_iff] using h.symm
  rw [hregroup]
  have hsum := sum_le_sum (fun r (_ : r ∈ (univ : Finset (Fin (d+1)))) => hfiber r)
  have hgeom : (∑ r : Fin (d+1), if r.val = 0 then 0 else t^r.val) ≤ 2*t := by
    have heq : (∑ r : Fin (d+1), if r.val = 0 then 0 else t^r.val) =
        t * ∑ i ∈ range d, t^i := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, ite_true, zero_add, Fin.val_succ, Nat.succ_ne_zero,
        ite_false, pow_succ, ← Finset.sum_mul, Fin.sum_univ_eq_sum_range]
      ring
    have hS : 0 ≤ ∑ i ∈ range d, t^i := by positivity
    have hG := geom_sum_mul_neg t d
    have hpow : 0 ≤ t^d := pow_nonneg ht _
    have hbound : (∑ i ∈ range d, t^i) ≤ 2 := by nlinarith
    rw [heq]
    nlinarith
  simpa only [t, mul_assoc] using hsum.trans hgeom

/-- For `2d ≤ n` and `b = 2^(d+2) (d+1)² / (n-2d+1)`, the off-diagonal entries
`matchingSubsetKernel` of the common pair support of `(S, T)` and `(S, σT)`, divided by `(n-d)!` and
by `b^|supp σ|`, sum over `σ ≠ 1` to at most `1/2`. -/
theorem matchingSubsetKernel_weighted_offdiagonal_le {d n : ℕ} (hn : 2*d ≤ n)
    (S T : OrderedTuple d n) :
    let b : ℝ := (2^(d+2)*(d+1)^2 : ℕ)/(n-2*d+1 : ℕ)
    (∑ σ : Equiv.Perm (Fin d), if σ = 1 then 0 else
      matchingSubsetKernel d n
        (orderedTuplePairSupport S T ∩ orderedTuplePairSupport S (orderedTupleReindex σ T)) /
        (Nat.factorial (n-d) : ℝ) / b^σ.supportFinset.card) ≤ 1/2 := by
  classical
  let g : ℝ := (n-2*d+1 : ℕ)
  let B : ℝ := (2 : ℝ)^(d+2)*((d : ℝ)+1)^2
  let b : ℝ := B/g
  have hg : 0 < g := by dsimp [g]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hb : 0 < b := div_pos hB hg
  have hcast : ((2^(d+2)*(d+1)^2 : ℕ) : ℝ)/(n-2*d+1 : ℕ) = b := by
    dsimp [b, B, g]
    push_cast
    rfl
  dsimp only
  rw [hcast]
  have hpoint (σ : Equiv.Perm (Fin d)) :
      matchingSubsetKernel d n
        (orderedTuplePairSupport S T ∩ orderedTuplePairSupport S (orderedTupleReindex σ T)) /
        (Nat.factorial (n-d) : ℝ) / b^σ.supportFinset.card ≤
      (2 : ℝ)^d * (1/B)^σ.supportFinset.card := by
    let Q := orderedTuplePairSupport S T ∩
      orderedTuplePairSupport S (orderedTupleReindex σ T)
    have hQ : Q.card ≤ d := by
      exact (card_le_card inter_subset_left).trans (orderedTuplePairSupport_card S T).le
    have hqr : Q.card+σ.supportFinset.card = d := by
      rw [show Q.card = ((univ : Finset (Fin d)).filter (fun i => σ i = i)).card from
        card_pairSupport_inter_reindex S T σ]
      simpa only [Equiv.Perm.supportFinset, card_univ, Fintype.card_fin] using
        card_filter_add_card_filter_not (s := univ) (fun i : Fin d => σ i = i)
    have h := matchingSubsetKernel_div_factorial_le hn Q hQ
    have hr : d-Q.card = σ.supportFinset.card := by omega
    rw [hr] at h
    have hp : (2 : ℝ)^Q.card ≤ 2^d := pow_le_pow_right₀ (by norm_num) hQ
    have hbound : matchingSubsetKernel d n Q/(Nat.factorial (n-d) : ℝ) ≤
        (2 : ℝ)^d/g^σ.supportFinset.card :=
      h.trans (div_le_div_of_nonneg_right hp (pow_nonneg hg.le _))
    calc
      _ ≤ ((2 : ℝ)^d/g^σ.supportFinset.card)/b^σ.supportFinset.card :=
        div_le_div_of_nonneg_right hbound (pow_nonneg hb.le _)
      _ = _ := by dsimp only [b]; rw [div_pow, one_div_pow]; field_simp
  have hsum :
      (∑ σ : Equiv.Perm (Fin d), if σ = 1 then 0 else
        matchingSubsetKernel d n
          (orderedTuplePairSupport S T ∩ orderedTuplePairSupport S (orderedTupleReindex σ T)) /
          (Nat.factorial (n-d) : ℝ) / b^σ.supportFinset.card) ≤
        (2 : ℝ)^d*(∑ σ : Equiv.Perm (Fin d), if σ = 1 then 0 else (1/B)^σ.supportFinset.card) := by
    rw [mul_sum]
    apply sum_le_sum
    intro σ hσ
    by_cases hh : σ = 1
    · simp [hh]
    · simp only [ite_eq_right hh]
      exact hpoint σ
  have hratio : (d : ℝ)^2/B ≤ 1/(2 : ℝ)^(d+2) := by
    have hdd : (d : ℝ)^2 ≤ ((d : ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
    dsimp [B]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [pow_pos (by norm_num : (0 : ℝ)<2) (d+2)]
  have hpow : (4 : ℝ) ≤ (2 : ℝ)^(d+2) := by
    calc
      _ = (2 : ℝ)^2 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have hsmall : (d : ℝ)^2*(1/B) ≤ 1/2 := by
    have hu : 1/(2 : ℝ)^(d+2) ≤ 1/2 := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith
    simpa only [div_eq_mul_inv, one_mul] using hratio.trans hu
  have hcount := perm_support_weight_sum_le d (by positivity : (0 : ℝ) ≤ 1/B) hsmall
  calc
    _ ≤ (2 : ℝ)^d*(2*(d : ℝ)^2*(1/B)) :=
      hsum.trans (mul_le_mul_of_nonneg_left hcount (by positivity))
    _ ≤ (2 : ℝ)^d*(2*(1/(2 : ℝ)^(d+2))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h := mul_le_mul_of_nonneg_left hratio (by norm_num : (0 : ℝ) ≤ 2)
      simpa only [div_eq_mul_inv, one_mul, mul_assoc] using h
    _ = 1/2 := by rw [pow_add]; norm_num; field_simp; ring


/-- For `2d ≤ n`, `2^(d+2) (d+1)² ≤ n-2d+1` and normalized `a`, with
`b = 2^(d+2) (d+1)² / (n-2d+1)`:
`(d!)² a(S,T)² ≤ 4 ∑_σ b^(2|supp σ|) · permConditionalMeanArray d n f S (σT)²`, where
`f = coefficientRepresentation a`. -/
theorem normalized_coefficient_le_weighted_conditional_means {d n : ℕ} (hn : 2*d ≤ n)
    (hbupper : (2^(d+2)*(d+1)^2 : ℕ) ≤ n-2*d+1)
    (a : CoefficientArray d n) (ha : IsNormalizedArray d a) (S T : OrderedTuple d n) :
    let b : ℝ := (2^(d+2)*(d+1)^2 : ℕ)/(n-2*d+1 : ℕ)
    (Nat.factorial d : ℝ)^2 * a S T ^ 2 ≤
      4*∑ σ : Equiv.Perm (Fin d), b^(2*σ.supportFinset.card) *
        permConditionalMeanArray d n (coefficientRepresentation a)
          S (orderedTupleReindex σ T)^2 := by
  classical
  let b : ℝ := (2^(d+2)*(d+1)^2 : ℕ)/(n-2*d+1 : ℕ)
  let C : ℝ := Nat.factorial d
  let w : Equiv.Perm (Fin d) → ℝ := fun σ => b^σ.supportFinset.card
  let f : Equiv.Perm (Fin d) → ℝ := fun σ => a S (orderedTupleReindex σ T)
  let y : Equiv.Perm (Fin d) → ℝ := fun σ =>
    permConditionalMeanArray d n (coefficientRepresentation a) S (orderedTupleReindex σ T)
  let k : Equiv.Perm (Fin d) → Equiv.Perm (Fin d) → ℝ := fun τ σ =>
    matchingSubsetKernel d n
      (orderedTuplePairSupport S (orderedTupleReindex τ T) ∩
        orderedTuplePairSupport S (orderedTupleReindex σ (orderedTupleReindex τ T))) /
      (Nat.factorial (n-d) : ℝ)
  have hb : 0 < b := by dsimp [b]; positivity
  have hb1 : b ≤ 1 := by
    dsimp [b]
    apply (div_le_one (by positivity)).mpr
    exact_mod_cast hbupper
  have hC : 0 < C := by dsimp [C]; positivity
  have hw (σ : Equiv.Perm (Fin d)) : 0 < w σ := pow_pos hb _
  have hk (τ σ : Equiv.Perm (Fin d)) : 0 ≤ k τ σ := by
    dsimp [k, matchingSubsetKernel]
    positivity
  have hkdiag (τ : Equiv.Perm (Fin d)) : 1 ≤ k τ 1 := by
    have hreindex : orderedTupleReindex (1 : Equiv.Perm (Fin d)) (orderedTupleReindex τ T) =
        orderedTupleReindex τ T := by rfl
    dsimp only [k]
    rw [hreindex, inter_self]
    apply (one_le_div (by positivity)).mpr
    exact factorial_le_matchingSubsetKernel_diagonal S (orderedTupleReindex τ T)
  have hrow (τ : Equiv.Perm (Fin d)) : y τ = C*∑ σ : Equiv.Perm (Fin d), k τ σ*f (τ*σ) := by
    have h := normalized_conditionalMean_eq_support_kernel a ha S (orderedTupleReindex τ T)
    change y τ = _ at h
    rw [h]
    dsimp only [C, k, f]
    rw [mul_div_assoc]
    congr 1
    rw [sum_div]
    apply sum_congr rfl
    intro σ hσ
    have htuple : orderedTupleReindex (τ*σ) T =
        orderedTupleReindex σ (orderedTupleReindex τ T) := by rfl
    rw [htuple]
    ring
  have hoff (τ : Equiv.Perm (Fin d)) :
      (∑ σ : Equiv.Perm (Fin d), if σ = 1 then 0 else k τ σ / w σ) ≤ 1/2 :=
    matchingSubsetKernel_weighted_offdiagonal_le hn S (orderedTupleReindex τ T)
  obtain ⟨τ, hτ, hmax⟩ := exists_max_image
    (univ : Finset (Equiv.Perm (Fin d))) (fun σ => w σ*|f σ|) (by exact ⟨1, mem_univ _⟩)
  let M : ℝ := w τ*|f τ|
  have hM : 0 ≤ M := mul_nonneg (hw τ).le (abs_nonneg _)
  have hmax' (σ : Equiv.Perm (Fin d)) : w σ*|f σ| ≤ M := hmax σ (mem_univ _)
  have hweights (σ : Equiv.Perm (Fin d)) : w τ*w σ ≤ w (τ*σ) := by
    have hs : (τ*σ).supportFinset.card ≤ τ.supportFinset.card+σ.supportFinset.card :=
      (card_le_card (Equiv.Perm.supportFinset_mul_subset τ σ)).trans (card_union_le _ _)
    dsimp only [w]
    rw [← pow_add]
    exact pow_le_pow_of_le_one hb.le hb1 hs
  have hterm (σ : Equiv.Perm (Fin d)) :
      w τ*(k τ σ*|f (τ*σ)|) ≤ M*(k τ σ/w σ) := by
    have hmul : (w τ*w σ)*|f (τ*σ)| ≤ M :=
      (mul_le_mul_of_nonneg_right (hweights σ) (abs_nonneg _)).trans (hmax' (τ*σ))
    calc
      _ = (k τ σ/w σ)*((w τ*w σ)*|f (τ*σ)|) := by field_simp [(hw σ).ne']
      _ ≤ (k τ σ/w σ)*M := mul_le_mul_of_nonneg_left hmul (div_nonneg (hk τ σ) (hw σ).le)
      _ = _ := mul_comm _ _
  let off : ℝ := ∑ σ : Equiv.Perm (Fin d), if σ = 1 then 0 else k τ σ*f (τ*σ)
  let offAbs : ℝ := ∑ σ : Equiv.Perm (Fin d), if σ = 1 then 0 else k τ σ*|f (τ*σ)|
  have hsplit : (∑ σ : Equiv.Perm (Fin d), k τ σ*f (τ*σ)) = k τ 1*f τ+off := by
    calc
      _ = ∑ σ : Equiv.Perm (Fin d),
          ((if σ = 1 then k τ σ*f (τ*σ) else 0)+
            (if σ = 1 then 0 else k τ σ*f (τ*σ))) := by
        apply sum_congr rfl
        intro σ hσ
        split_ifs <;> ring
      _ = _ := by rw [sum_add_distrib]; simp [off]
  have habs : |off| ≤ offAbs := by
    calc
      _ ≤ ∑ σ : Equiv.Perm (Fin d), |if σ = 1 then 0 else k τ σ*f (τ*σ)| :=
        abs_sum_le_sum_abs _ _
      _ = _ := by
        apply sum_congr rfl
        intro σ hσ
        split_ifs
        · exact abs_zero
        · rw [abs_mul, abs_of_nonneg (hk τ σ)]
  have hdiag : C*k τ 1*f τ = y τ-C*off := by rw [hrow, hsplit]; ring
  have hbasic : C*|f τ| ≤ |y τ|+C*offAbs := by
    calc
      _ ≤ C*k τ 1*|f τ| := by
        have h := mul_le_mul_of_nonneg_left (hkdiag τ)
          (mul_nonneg hC.le (abs_nonneg (f τ)))
        nlinarith only [h]
      _ = |C*k τ 1*f τ| := by rw [abs_mul, abs_mul, abs_of_pos hC, abs_of_nonneg (hk τ 1)]
      _ = |y τ-C*off| := congrArg abs hdiag
      _ ≤ |y τ|+|C*off| := abs_sub _ _
      _ ≤ _ := by
        rw [abs_mul, abs_of_pos hC]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left habs hC.le)
  have hweighted : w τ*offAbs ≤ M/2 := by
    calc
      _ = ∑ σ : Equiv.Perm (Fin d),
          if σ = 1 then 0 else w τ*(k τ σ*|f (τ*σ)|) := by
        dsimp only [offAbs]
        rw [mul_sum]
        apply sum_congr rfl
        intro σ hσ
        split_ifs <;> simp
      _ ≤ ∑ σ : Equiv.Perm (Fin d), if σ = 1 then 0 else M*(k τ σ/w σ) := by
        apply sum_le_sum
        intro σ hσ
        split_ifs
        · exact le_rfl
        · exact hterm σ
      _ = M*(∑ σ : Equiv.Perm (Fin d), if σ = 1 then 0 else k τ σ/w σ) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro σ hσ
        split_ifs <;> simp
      _ ≤ M*(1/2) := mul_le_mul_of_nonneg_left (hoff τ) hM
      _ = _ := by ring
  have hlinear : C*M ≤ 2*(w τ*|y τ|) := by
    have h := mul_le_mul_of_nonneg_left hbasic (hw τ).le
    have he := mul_le_mul_of_nonneg_left hweighted hC.le
    dsimp only [M] at *
    nlinarith
  have hbase : |a S T| ≤ M := by
    have ht : orderedTupleReindex (1 : Equiv.Perm (Fin d)) T = T := rfl
    simpa only [w, f, Equiv.Perm.supportFinset_one, card_empty, pow_zero, one_mul, ht] using hmax' 1
  have hsquare : C^2*a S T^2 ≤ 4*(w τ)^2*(y τ)^2 := by
    have hl := mul_le_mul_of_nonneg_left hbase hC.le
    have hlin := hl.trans hlinear
    have hsq := (sq_le_sq₀ (by positivity : 0 ≤ C*|a S T|)
      (by positivity : 0 ≤ 2*(w τ*|y τ|))).mpr hlin
    simpa only [mul_pow, sq_abs, show (2 : ℝ)^2 = 4 by norm_num, mul_assoc] using hsq
  have hsingle :
      b^(2*τ.supportFinset.card)*(y τ)^2 ≤
        ∑ σ : Equiv.Perm (Fin d), b^(2*σ.supportFinset.card)*(y σ)^2 :=
    single_le_sum (f := fun σ : Equiv.Perm (Fin d) => b^(2*σ.supportFinset.card)*(y σ)^2)
      (fun σ hσ => by positivity) (mem_univ τ)
  change C^2*a S T^2 ≤ 4*∑ σ : Equiv.Perm (Fin d), b^(2*σ.supportFinset.card)*(y σ)^2
  calc
    _ ≤ 4*(w τ)^2*(y τ)^2 := hsquare
    _ = 4*(b^(2*τ.supportFinset.card)*(y τ)^2) := by dsimp [w]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsingle (by norm_num)


/-- For `1 ≤ d`, `2^(19d) < n` and normalized `a`:
`(d!)² a(S,T)² ≤ 4 ∑_σ permConditionalMeanArray d n f S (σT)² / n^|supp σ|`, where
`f = coefficientRepresentation a`. Each coordinate moved by `σ` costs a factor `1/n`. -/
theorem normalized_coefficient_le_moved_conditional_means {d n : ℕ}
    (hd : 1 ≤ d) (hn : 2^(19*d) < n)
    (a : CoefficientArray d n) (ha : IsNormalizedArray d a) (S T : OrderedTuple d n) :
    (Nat.factorial d : ℝ)^2*a S T^2 ≤
      4*∑ σ : Equiv.Perm (Fin d),
        permConditionalMeanArray d n (coefficientRepresentation a)
          S (orderedTupleReindex σ T)^2 / (n : ℝ)^σ.supportFinset.card := by
  classical
  let B : ℕ := 2^(d+2)*(d+1)^2
  let g : ℕ := n-2*d+1
  let b : ℝ := (B : ℝ)/g
  have hd2 : d+1 ≤ 2^d := Nat.lt_two_pow_self
  have hB : 0 < B := by dsimp [B]; positivity
  have hbig : 4*B^2 ≤ n := by
    have hpow : 4*B^2 ≤ 2^(6*d+6) := by
      calc
        _ ≤ 4*(2^(d+2)*(2^d)^2)^2 := by
          dsimp only [B]
          gcongr
        _ = _ := by ring
    exact hpow.trans ((Nat.pow_le_pow_right (by norm_num) (by omega : 6*d+6 ≤ 19*d)).trans hn.le)
  have hfour : 4*d ≤ n := by
    calc
      _ ≤ 4*2^d := Nat.mul_le_mul_left 4 ((Nat.le_succ d).trans hd2)
      _ = 2^(d+2) := by ring
      _ ≤ 2^(19*d) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ n := hn.le
  have hg : 0 < g := by dsimp [g]; omega
  have hng : n ≤ 2*g := by dsimp [g]; omega
  have hnpos : 0 < n := by omega
  have hBN : (4 : ℝ)*(B : ℝ)^2 ≤ n := by exact_mod_cast hbig
  have hNG : (n : ℝ) ≤ 2*(g : ℝ) := by exact_mod_cast hng
  have hNP : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hGP : (0 : ℝ) < g := by exact_mod_cast hg
  have hBP : (0 : ℝ) < B := by exact_mod_cast hB
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hmul : (n : ℝ)*(B : ℝ)^2 ≤ (g : ℝ)^2 := by
    have h1 := mul_le_mul_of_nonneg_left hBN hNP.le
    have h2 := mul_self_le_mul_self hNP.le hNG
    nlinarith only [h1, h2]
  have hBg : B ≤ g := by
    have hcast : (B : ℝ) ≤ g := by nlinarith
    exact_mod_cast hcast
  have hb2 : b^2 ≤ 1/(n : ℝ) := by
    dsimp only [b]
    rw [div_pow]
    apply (div_le_div_iff₀ (pow_pos hGP 2) hNP).mpr
    nlinarith only [hmul]
  have h := normalized_coefficient_le_weighted_conditional_means
    (by omega : 2*d ≤ n) hBg a ha S T
  change (Nat.factorial d : ℝ)^2*a S T^2 ≤
    4*∑ σ : Equiv.Perm (Fin d), b^(2*σ.supportFinset.card)*
      permConditionalMeanArray d n (coefficientRepresentation a) S (orderedTupleReindex σ T)^2 at h
  refine h.trans (mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by norm_num))
  intro σ hσ
  have hw : b^(2*σ.supportFinset.card) ≤ (1/(n : ℝ))^σ.supportFinset.card := by
    rw [pow_mul]
    gcongr
  calc
    _ ≤ (1/(n : ℝ))^σ.supportFinset.card *
        permConditionalMeanArray d n (coefficientRepresentation a) S (orderedTupleReindex σ T)^2 :=
      mul_le_mul_of_nonneg_right hw (sq_nonneg _)
    _ = _ := by rw [one_div_pow]; ring

end
end Slice.SymmetricGroup
