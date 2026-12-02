import Slice.SymmetricGroup.Gram.Prefix.Coordinate
import Slice.SymmetricGroup.Gram.Prefix.Guarded

/-!
# Pairings of fixed-head parts with tests on retained coordinates

For a normalized array `a` of degree `h + (j + r)`, the fixed-head part
`coefficientPrefixPart a R V` (degree `j + r` on `n - s` points) is tested against an array `b`
of degree `j` read on `j` of its coordinates. As in `Slice.SymmetricGroup.Gram.Prefix.Coordinate`,
the `r` omitted coordinates move onto the prefix (`coefficientPrefixPart_all_marginal_pairing`).
The squared raw coefficients that appear are bounded by the analytic influences of `a` at the
sub-prefixes of size `h` (`coefficientPrefixPart_boundary_mass_le`), and Cauchy–Schwarz bounds the
squared pairing (`coefficientPrefixPart_split_test_sq_le`, and
`coefficientPrefixPart_coordinate_sq_le` for arbitrary coordinate maps).
-/

open Finset
open scoped BigOperators
noncomputable section
namespace Slice.SymmetricGroup
open AnalyticContraction

/-- For normalized `a`, the pairing of `coefficientPrefixPart a R V` with a test `B` of `j` of its
`j + r` coordinates equals `C(h+j+r, h)` times the sum over `P, Q` of `B P Q` times the sum of the
raw coefficients of `a` with head on matched prefix pairs `R ∘ I, V ∘ I` and the `r` omitted
coordinates placed on `R` and `V`. -/
theorem coefficientPrefixPart_all_marginal_pairing {h j r s n : ℕ}
    (a : CoefficientArray (h+(j+r)) n) (ha : IsNormalizedArray (h+(j+r)) a)
    (R V : OrderedTuple s n) (σ τ : Equiv.Perm (Fin (j+r)))
    (B : (Fin j → Fin (n-s)) → (Fin j → Fin (n-s)) → ℝ) :
    (∑ S : OrderedTuple (j+r) (n-s), ∑ T : OrderedTuple (j+r) (n-s),
      coefficientPrefixPart (h := h) (k := j+r) a R V S T*
        B (fun q => S.val (σ (Fin.castAdd r q))) (fun q => T.val (τ (Fin.castAdd r q)))) =
      ((h+(j+r)).choose h : ℝ)*
        ∑ P : Fin j → Fin (n-s), ∑ Q : Fin j → Fin (n-s),
          (∑ I : Fin h → Fin s, ∑ X : Fin r → Fin s, ∑ Y : Fin r → Fin s, rawCoefficient a
            (Fin.append (fun i => R.val (I i)) (fun q => Fin.append
              (fun i => orderedTupleEmbeddingComplement ⟨R.val,R.property⟩ (P i))
              (fun i => R.val (X i)) (σ.symm q)))
            (Fin.append (fun i => V.val (I i)) (fun q => Fin.append
              (fun i => orderedTupleEmbeddingComplement ⟨V.val,V.property⟩ (Q i))
              (fun i => V.val (Y i)) (τ.symm q))))*B P Q := by
  classical
  rw [raw_coefficient_coordinate_split_pairing]
  simp_rw [rawCoefficient_coefficientPrefixPart]
  simp only [← mul_sum,mul_assoc]
  apply congrArg (fun z : ℝ => ((h+(j+r)).choose h : ℝ)*z)
  apply sum_congr rfl
  intro P hP
  apply sum_congr rfl
  intro Q hQ
  apply congrArg (fun z : ℝ => z*B P Q)
  have hmap (U : Fin (n-s) → Fin n) (Z : Fin j → Fin (n-s)) (T : Fin r → Fin (n-s))
      (ρ : Equiv.Perm (Fin (j+r))) :
      (fun q => U (Fin.append Z T (ρ.symm q))) =
        (fun q => Fin.append (fun i => U (Z i)) (fun i => U (T i)) (ρ.symm q)) := by
    funext q
    refine Fin.addCases (fun i => ?_) (fun i => ?_) (ρ.symm q) <;>
      simp only [Fin.append_left,Fin.append_right]
  simp_rw [hmap]
  conv_lhs => enter [2,X]; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro I hI
  exact normalized_permuted_tail_sum_complements a ha
    (fun i => R.val (I i)) (fun i => V.val (I i)) σ τ _ _ R V

/-- The sum of the squared raw coefficients appearing in
`coefficientPrefixPart_all_marginal_pairing` is at most `n^(j+r) / ((h+j+r)!)²` times the sum, over
sub-prefixes `H` of size `h`, of the analytic influence
`permAnalyticInfluenceLayer a (R ∘ H) (V ∘ H)`. -/
theorem coefficientPrefixPart_boundary_mass_le {h j r s n : ℕ} (hn : 0 < n)
    (a : CoefficientArray (h+(j+r)) n) (R V : OrderedTuple s n)
    (σ τ : Equiv.Perm (Fin (j+r))) :
    (∑ I : Fin h → Fin s, ∑ P : Fin j → Fin (n-s), ∑ Q : Fin j → Fin (n-s),
      ∑ X : Fin r → Fin s, ∑ Y : Fin r → Fin s, rawCoefficient a
        (Fin.append (fun i => R.val (I i)) (fun q => Fin.append
          (fun i => orderedTupleEmbeddingComplement ⟨R.val,R.property⟩ (P i))
          (fun i => R.val (X i)) (σ.symm q)))
        (Fin.append (fun i => V.val (I i)) (fun q => Fin.append
          (fun i => orderedTupleEmbeddingComplement ⟨V.val,V.property⟩ (Q i))
          (fun i => V.val (Y i)) (τ.symm q)))^2) ≤
      ((n : ℝ)^(j+r)/(Nat.factorial (h+(j+r)) : ℝ)^2)*
        ∑ H : OrderedTuple h s, permAnalyticInfluenceLayer (Nat.le_add_right h (j+r)) a
          ⟨fun i => R.val (H.val i),R.property.comp H.property⟩
          ⟨fun i => V.val (H.val i),V.property.comp H.property⟩ := by
  classical
  let U (A : OrderedTuple s n) (ρ : Equiv.Perm (Fin (j+r)))
      (P : Fin j → Fin (n-s)) (X : Fin r → Fin s) : Fin (j+r) → Fin n :=
    fun q => Fin.append (fun i => orderedTupleEmbeddingComplement ⟨A.val,A.property⟩ (P i))
      (fun i => A.val (X i)) (ρ.symm q)
  let F (I : Fin h → Fin s) : ℝ :=
    ∑ P : Fin j → Fin (n-s), ∑ Q : Fin j → Fin (n-s),
      ∑ X : Fin r → Fin s, ∑ Y : Fin r → Fin s,
        rawCoefficient a (Fin.append (fun i => R.val (I i)) (U R σ P X))
          (Fin.append (fun i => V.val (I i)) (U V τ Q Y))^2
  have hbad (I : Fin h → Fin s) (hI : ¬Function.Injective I) : F I=0 := by
    have hnoninj (P : Fin (j+r) → Fin n) :
        ¬Function.Injective (Fin.append (fun i => R.val (I i)) P) := by
      intro hh
      apply hI
      intro i l hil
      apply (Fin.append_injective_iff.mp hh).1
      exact congrArg R.val hil
    simp only [F,rawCoefficient,dite_eq_right (hnoninj _),zero_pow (by decide : 2 ≠ 0),sum_const_zero]
  have hordered : (∑ I : Fin h → Fin s, F I)=∑ H : OrderedTuple h s, F H.val := by
    change _ = ∑ H : {I : Fin h → Fin s // Function.Injective I}, F H.val
    rw [← sum_subtype (s := (univ : Finset (Fin h → Fin s)).filter Function.Injective)
      (by simp) F,sum_filter]
    apply sum_congr rfl
    intro I hI
    by_cases hi : Function.Injective I
    · simp only [hi,ite_true]
    · simp only [hi,ite_false,hbad I hi]
  have hinj (A : OrderedTuple s n) (ρ : Equiv.Perm (Fin (j+r))) :
      Function.Injective (fun z : (Fin j → Fin (n-s)) × (Fin r → Fin s) => U A ρ z.1 z.2) := by
    intro z z' hz
    apply Prod.ext
    · funext i
      apply (orderedTupleEmbeddingComplement ⟨A.val,A.property⟩).injective
      have hv := congrFun hz (ρ (Fin.castAdd r i))
      simpa only [U,Equiv.symm_apply_apply,Fin.append_left] using hv
    · funext i
      apply A.property
      have hv := congrFun hz (ρ (Fin.natAdd j i))
      simpa only [U,Equiv.symm_apply_apply,Fin.append_right] using hv
  have hselect (H : OrderedTuple h s) :
      F H.val ≤ ((n : ℝ)^(j+r)/(Nat.factorial (h+(j+r)) : ℝ)^2)*
        permAnalyticInfluenceLayer (Nat.le_add_right h (j+r)) a
          ⟨fun i => R.val (H.val i),R.property.comp H.property⟩
          ⟨fun i => V.val (H.val i),V.property.comp H.property⟩ := by
    let Z := ((Fin j → Fin (n-s)) × (Fin j → Fin (n-s))) ×
      ((Fin r → Fin s) × (Fin r → Fin s))
    let Y := (Fin (j+r) → Fin n) × (Fin (j+r) → Fin n)
    let f : Z → Y := fun z => (U R σ z.1.1 z.2.1,U V τ z.1.2 z.2.2)
    have hf : Function.Injective f := by
      intro z z' hz
      have hS := @hinj R σ (z.1.1,z.2.1) (z'.1.1,z'.2.1) (Prod.mk.inj hz).1
      have hT := @hinj V τ (z.1.2,z.2.2) (z'.1.2,z'.2.2) (Prod.mk.inj hz).2
      exact Prod.ext (Prod.ext (Prod.mk.inj hS).1 (Prod.mk.inj hT).1)
        (Prod.ext (Prod.mk.inj hS).2 (Prod.mk.inj hT).2)
    let HR : OrderedTuple h n := ⟨fun i => R.val (H.val i),R.property.comp H.property⟩
    let HV : OrderedTuple h n := ⟨fun i => V.val (H.val i),V.property.comp H.property⟩
    have hh := sum_le_sum_of_injOn (s := (univ : Finset Z)) (t := (univ : Finset Y))
      (f := fun z => rawCoefficient a (Fin.append HR.val (f z).1) (Fin.append HV.val (f z).2)^2)
      (g := fun z => rawCoefficient a (Fin.append HR.val z.1) (Fin.append HV.val z.2)^2) f
      (fun x hx y hy hxy => hf hxy) (subset_univ _)
      (by intro z hz; exact le_rfl) (by intro z hz hnot; positivity)
    simp only [Z,Y,f,Fintype.sum_prod_type] at hh
    exact hh.trans_eq (raw_coefficient_prefix_square_sum hn a HR HV)
  change (∑ I : Fin h → Fin s, F I) ≤ _
  rw [hordered]
  exact (sum_le_sum (fun H hH => hselect H)).trans_eq (by simp only [← mul_sum])

/-- For normalized `a`, the squared pairing of `coefficientPrefixPart a R V` with a degree-`j` array
`b` read on `j` of the `j + r` coordinates (reordered by `σ, τ`) is at most
`C(h+j+r, h)² s^(h+2r) n^(j+r) / ((h+j+r)!)²` times
`∑_H permAnalyticInfluenceLayer a (R ∘ H) (V ∘ H)` times `‖b‖²`. -/
theorem coefficientPrefixPart_split_test_sq_le {h j r s n : ℕ} (hn : 0 < n)
    (a : CoefficientArray (h+(j+r)) n) (ha : IsNormalizedArray (h+(j+r)) a)
    (R V : OrderedTuple s n) (σ τ : Equiv.Perm (Fin (j+r))) (b : CoefficientArray j (n-s)) :
    (∑ S : OrderedTuple (j+r) (n-s), ∑ T : OrderedTuple (j+r) (n-s),
      coefficientPrefixPart (h := h) (k := j+r) a R V S T*rawCoefficient b
        (fun q => S.val (σ (Fin.castAdd r q))) (fun q => T.val (τ (Fin.castAdd r q))))^2 ≤
      (((h+(j+r)).choose h : ℝ)^2*(s : ℝ)^(h+2*r)*(n : ℝ)^(j+r)/
        (Nat.factorial (h+(j+r)) : ℝ)^2)*
        (∑ H : OrderedTuple h s, permAnalyticInfluenceLayer (Nat.le_add_right h (j+r)) a
          ⟨fun i => R.val (H.val i),R.property.comp H.property⟩
          ⟨fun i => V.val (H.val i),V.property.comp H.property⟩)*
        ∑ P : OrderedTuple j (n-s), ∑ Q : OrderedTuple j (n-s), b P Q^2 := by
  classical
  let C (P Q : Fin j → Fin (n-s)) (I : Fin h → Fin s) (X Y : Fin r → Fin s) : ℝ :=
    rawCoefficient a
      (Fin.append (fun i => R.val (I i)) (fun q => Fin.append
        (fun i => orderedTupleEmbeddingComplement ⟨R.val,R.property⟩ (P i))
        (fun i => R.val (X i)) (σ.symm q)))
      (Fin.append (fun i => V.val (I i)) (fun q => Fin.append
        (fun i => orderedTupleEmbeddingComplement ⟨V.val,V.property⟩ (Q i))
        (fun i => V.val (Y i)) (τ.symm q)))
  let M (P Q : Fin j → Fin (n-s)) : ℝ :=
    ∑ I : Fin h → Fin s, ∑ X : Fin r → Fin s, ∑ Y : Fin r → Fin s, C P Q I X Y
  let L : ℝ := ∑ H : OrderedTuple h s, permAnalyticInfluenceLayer (Nat.le_add_right h (j+r)) a
    ⟨fun i => R.val (H.val i),R.property.comp H.property⟩
    ⟨fun i => V.val (H.val i),V.property.comp H.property⟩
  have hmass : (∑ P : Fin j → Fin (n-s), ∑ Q : Fin j → Fin (n-s),
      ∑ I : Fin h → Fin s, ∑ X : Fin r → Fin s, ∑ Y : Fin r → Fin s, C P Q I X Y^2) ≤
      ((n : ℝ)^(j+r)/(Nat.factorial (h+(j+r)) : ℝ)^2)*L := by
    conv_lhs => enter [2,P]; rw [sum_comm]
    rw [sum_comm]
    exact coefficientPrefixPart_boundary_mass_le hn a R V σ τ
  have hpoint (P Q : Fin j → Fin (n-s)) : (M P Q)^2 ≤
      (s : ℝ)^(h+2*r)*∑ I : Fin h → Fin s, ∑ X : Fin r → Fin s,
        ∑ Y : Fin r → Fin s, C P Q I X Y^2 := by
    let Z := (Fin h → Fin s) × (Fin r → Fin s) × (Fin r → Fin s)
    have hcard : (Fintype.card Z : ℝ)=(s : ℝ)^(h+2*r) := by
      simp only [Z,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow]
      rw [← pow_add,← pow_add]
      congr 1
      omega
    have hh := sum_mul_sq_le_sq_mul_sq (univ : Finset Z)
      (fun z => C P Q z.1 z.2.1 z.2.2) (fun _ => (1 : ℝ))
    simp only [mul_one,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,hcard] at hh
    simpa only [M,Z,Fintype.sum_prod_type,mul_comm] using hh
  have hMsq : (∑ P : Fin j → Fin (n-s), ∑ Q : Fin j → Fin (n-s), (M P Q)^2) ≤
      (s : ℝ)^(h+2*r)*(((n : ℝ)^(j+r)/(Nat.factorial (h+(j+r)) : ℝ)^2)*L) := by
    have hh : (∑ P : Fin j → Fin (n-s), ∑ Q : Fin j → Fin (n-s), (M P Q)^2) ≤
        ∑ P : Fin j → Fin (n-s), ∑ Q : Fin j → Fin (n-s),
          (s : ℝ)^(h+2*r)*∑ I : Fin h → Fin s, ∑ X : Fin r → Fin s,
            ∑ Y : Fin r → Fin s, C P Q I X Y^2 :=
      sum_le_sum (fun P hP => sum_le_sum (fun Q hQ => hpoint P Q))
    simp only [← mul_sum] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hmass (by positivity))
  have hpair := coefficientPrefixPart_all_marginal_pairing a ha R V σ τ (rawCoefficient b)
  rw [hpair,mul_pow]
  have hcs := sum_mul_sq_le_sq_mul_sq
    (univ : Finset ((Fin j → Fin (n-s)) × (Fin j → Fin (n-s))))
    (fun z => M z.1 z.2) (fun z => rawCoefficient b z.1 z.2)
  simp only [Fintype.sum_prod_type] at hcs
  rw [raw_coefficient_square_sum b] at hcs
  have hh := mul_le_mul_of_nonneg_left
    (hcs.trans (mul_le_mul_of_nonneg_right hMsq (by positivity)))
    (sq_nonneg ((h+(j+r)).choose h : ℝ))
  convert hh using 1
  dsimp only [M,C,L]
  ring

/-- `coefficientPrefixPart_split_test_sq_le` for arbitrary coordinate maps
`I J : Fin j → Fin (j+r)`: injective maps come from coordinate permutations, and the pairing
vanishes when either map is not injective. -/
theorem coefficientPrefixPart_coordinate_sq_le {h j r s n : ℕ} (hn : 0 < n)
    (a : CoefficientArray (h+(j+r)) n) (ha : IsNormalizedArray (h+(j+r)) a)
    (R V : OrderedTuple s n) (b : CoefficientArray j (n-s)) (I J : Fin j → Fin (j+r)) :
    (∑ S : OrderedTuple (j+r) (n-s), ∑ T : OrderedTuple (j+r) (n-s),
      coefficientPrefixPart (h := h) (k := j+r) a R V S T*rawCoefficient b
        (fun q => S.val (I q)) (fun q => T.val (J q)))^2 ≤
      (((h+(j+r)).choose h : ℝ)^2*(s : ℝ)^(h+2*r)*(n : ℝ)^(j+r)/
        (Nat.factorial (h+(j+r)) : ℝ)^2)*
        (∑ H : OrderedTuple h s, permAnalyticInfluenceLayer (Nat.le_add_right h (j+r)) a
          ⟨fun i => R.val (H.val i),R.property.comp H.property⟩
          ⟨fun i => V.val (H.val i),V.property.comp H.property⟩)*
        ∑ P : OrderedTuple j (n-s), ∑ Q : OrderedTuple j (n-s), b P Q^2 := by
  classical
  have hL : 0 ≤ ∑ H : OrderedTuple h s, permAnalyticInfluenceLayer (Nat.le_add_right h (j+r)) a
      ⟨fun i => R.val (H.val i),R.property.comp H.property⟩
      ⟨fun i => V.val (H.val i),V.property.comp H.property⟩ := by
    apply sum_nonneg
    intro H hH
    unfold permAnalyticInfluenceLayer
    positivity
  by_cases hI : Function.Injective I
  · by_cases hJ : Function.Injective J
    · obtain ⟨σ,hσ⟩ := ForMathlib.exists_coordinate_permutation I hI
      obtain ⟨τ,hτ⟩ := ForMathlib.exists_coordinate_permutation J hJ
      have hh := coefficientPrefixPart_split_test_sq_le hn a ha R V σ τ b
      simpa only [hσ,hτ] using hh
    · have hbad (T : OrderedTuple (j+r) (n-s)) : ¬Function.Injective (fun q => T.val (J q)) :=
        fun hh => hJ (by intro i l hil; exact hh (congrArg T.val hil))
      have hz (S T : OrderedTuple (j+r) (n-s)) :
          rawCoefficient b (fun q => S.val (I q)) (fun q => T.val (J q))=0 := by
        by_cases hS : Function.Injective (fun q => S.val (I q)) <;>
          simp only [rawCoefficient,hS,hbad T,dite_true,dite_false]
      simp only [hz,mul_zero,sum_const_zero,zero_pow (by decide : 2 ≠ 0)]
      positivity
  · have hbad (S : OrderedTuple (j+r) (n-s)) : ¬Function.Injective (fun q => S.val (I q)) :=
      fun hh => hI (by intro i l hil; exact hh (congrArg S.val hil))
    simp only [rawCoefficient,dite_eq_right (hbad _),mul_zero,sum_const_zero,zero_pow (by decide : 2 ≠ 0)]
    positivity

end Slice.SymmetricGroup
