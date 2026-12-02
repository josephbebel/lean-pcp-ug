import ForMathlib.Data.Fin.CoordinatePartition
import Slice.SymmetricGroup.Gram.Prefix.Means

/-!
# Moving omitted coordinates onto the prefix

A coefficient array of degree `j + r` is tested against an array of degree `j` that reads only
`j` of its coordinates, in arbitrary orders `σ, τ` on the two sides. Summing a normalized array
over each of the `r` omitted coordinates on the complement of a prefix equals minus the sum over
the prefix itself; doing this on both sides moves all `r` omitted coordinates onto the prefix
without a change of sign (`normalized_permuted_tail_sum_complements`,
`coefficientAvoidance_all_marginal_pairing`). The resulting coefficients are distinct raw
coefficients of the original array, so Cauchy–Schwarz bounds the squared pairing of
`coefficientAvoidance a R V` with the test by `s^(2r) ‖a‖² ‖b‖²`
(`coefficientAvoidance_split_test_sq_le`, and `coefficientAvoidance_coordinate_sq_le` for arbitrary
coordinate maps).
-/

open Finset
open scoped BigOperators
noncomputable section
namespace Slice.SymmetricGroup
open AnalyticContraction

/-- For a normalized array `a` of degree `h + (j + r)`, fixed head values `HS, HT` and fixed
values `X, Y` on `j` coordinates, summing the raw coefficients over the remaining `r` coordinates
placed in the complements of `R` and `V` gives the same total as placing them in `R` and `V`. -/
theorem normalized_permuted_tail_sum_complements {h j r s n : ℕ}
    (a : CoefficientArray (h+(j+r)) n) (ha : IsNormalizedArray (h+(j+r)) a)
    (HS HT : Fin h → Fin n) (σ τ : Equiv.Perm (Fin (j+r)))
    (X Y : Fin j → Fin n) (R V : OrderedTuple s n) :
    (∑ S : Fin r → Fin (n-s), ∑ T : Fin r → Fin (n-s), rawCoefficient a
      (Fin.append HS (fun q => Fin.append X
        (fun i => orderedTupleEmbeddingComplement ⟨R.val,R.property⟩ (S i)) (σ.symm q)))
      (Fin.append HT (fun q => Fin.append Y
        (fun i => orderedTupleEmbeddingComplement ⟨V.val,V.property⟩ (T i)) (τ.symm q)))) =
    ∑ S : Fin r → Fin s, ∑ T : Fin r → Fin s, rawCoefficient a
      (Fin.append HS (fun q => Fin.append X (fun i => R.val (S i)) (σ.symm q)))
      (Fin.append HT (fun q => Fin.append Y (fun i => V.val (T i)) (τ.symm q))) := by
  classical
  have happend {p q : ℕ} (H : Fin p → Fin n) (S : Fin q → Fin n) (i : Fin q) (x : Fin n) :
      Fin.append H (Function.update S i x)=
        Function.update (Fin.append H S : Fin (p+q) → Fin n) (Fin.natAdd p i) x := by
    funext z
    refine Fin.addCases (fun l => ?_) (fun l => ?_) z
    · have hne : Fin.castAdd q l ≠ Fin.natAdd p i := by
        intro heq
        have hv := congrArg (fun z : Fin (p+q) => z.val) heq
        simp only [Fin.val_castAdd,Fin.val_natAdd] at hv
        have hl := l.isLt
        omega
      simp [Function.update,hne]
    · by_cases hl : l=i <;> simp [Function.update,hl]
  have hinner (ρ : Equiv.Perm (Fin (j+r))) (H : Fin j → Fin n) (S : Fin r → Fin n)
      (i : Fin r) (x : Fin n) :
      (fun q => Fin.append H (Function.update S i x) (ρ.symm q)) =
        Function.update (fun q => Fin.append H S (ρ.symm q)) (ρ (Fin.natAdd j i)) x := by
    rw [happend]
    funext q
    by_cases hq : q=ρ (Fin.natAdd j i)
    · subst q
      simp
    · have hne : ρ.symm q ≠ Fin.natAdd j i := by
        intro heq
        apply hq
        simpa only [Equiv.apply_symm_apply] using congrArg ρ heq
      simp [Function.update,hq,hne]
  have hupdate (H0 : Fin h → Fin n) (ρ : Equiv.Perm (Fin (j+r)))
      (H : Fin j → Fin n) (S : Fin r → Fin n) (i : Fin r) (x : Fin n) :
      Fin.append H0 (fun q => Fin.append H (Function.update S i x) (ρ.symm q)) =
        Function.update (Fin.append H0 (fun q => Fin.append H S (ρ.symm q)))
          (Fin.natAdd h (ρ (Fin.natAdd j i))) x := by
    rw [hinner,happend]
  have hzSource (d : ℕ) (b : CoefficientArray d n) (hb : IsNormalizedArray d b)
      (i : Fin d) (S T : Fin d → Fin n) : (∑ x : Fin n, rawCoefficient b (Function.update S i x) T)=0 := by
    cases d with
    | zero => exact Fin.elim0 i
    | succ d => exact sum_rawCoefficient_source_update b hb.source i S T
  have hzTarget (d : ℕ) (b : CoefficientArray d n) (hb : IsNormalizedArray d b)
      (i : Fin d) (S T : Fin d → Fin n) : (∑ x : Fin n, rawCoefficient b S (Function.update T i x))=0 := by
    cases d with
    | zero => exact Fin.elim0 i
    | succ d => exact sum_rawCoefficient_target_update b hb.target i S T
  have hsource (T : Fin (h+(j+r)) → Fin n) (i : Fin r) (S : Fin r → Fin n) :
      (∑ x : Fin n, rawCoefficient a
        (Fin.append HS (fun q => Fin.append X (Function.update S i x) (σ.symm q))) T)=0 := by
    simp_rw [hupdate]
    exact hzSource _ a ha _ _ T
  have htarget (S : Fin (h+(j+r)) → Fin n) (i : Fin r) (T : Fin r → Fin n) :
      (∑ x : Fin n, rawCoefficient a S
        (Fin.append HT (fun q => Fin.append Y (Function.update T i x) (τ.symm q))))=0 := by
    simp_rw [hupdate]
    exact hzTarget _ a ha _ S _
  have hs (T : Fin r → Fin (n-s)) := sum_complement_tuple_eq_sign_prefix R
    (fun S : Fin r → Fin n => rawCoefficient a
      (Fin.append HS (fun q => Fin.append X S (σ.symm q)))
      (Fin.append HT (fun q => Fin.append Y
        (fun i => orderedTupleEmbeddingComplement ⟨V.val,V.property⟩ (T i)) (τ.symm q))))
    (hsource _)
  have ht (S : Fin r → Fin s) := sum_complement_tuple_eq_sign_prefix V
    (fun T : Fin r → Fin n => rawCoefficient a
      (Fin.append HS (fun q => Fin.append X (fun i => R.val (S i)) (σ.symm q)))
      (Fin.append HT (fun q => Fin.append Y T (τ.symm q)))) (htarget _)
  rw [sum_comm]
  simp_rw [hs]
  rw [← mul_sum,sum_comm]
  simp_rw [ht]
  rw [← mul_sum,← mul_assoc,← mul_pow]
  norm_num

/-- Rewrites the pairing `∑_{S,T} A S T · B(S ∘ σ|_j, T ∘ τ|_j)` of an array of degree `j + r` with
a test `B` of `j` coordinates as `∑_{P,Q} (∑_{X,Y} raw A (P ++ X, Q ++ Y)) · B P Q`, where `X, Y`
range over all values of the `r` omitted coordinates and the coordinates are reordered by
`σ, τ`. -/
theorem raw_coefficient_coordinate_split_pairing {j r m : ℕ}
    (A : CoefficientArray (j+r) m) (σ τ : Equiv.Perm (Fin (j+r)))
    (B : (Fin j → Fin m) → (Fin j → Fin m) → ℝ) :
    (∑ S : OrderedTuple (j+r) m, ∑ T : OrderedTuple (j+r) m,
      A S T*B (fun q => S.val (σ (Fin.castAdd r q))) (fun q => T.val (τ (Fin.castAdd r q)))) =
      ∑ P : Fin j → Fin m, ∑ Q : Fin j → Fin m,
        (∑ X : Fin r → Fin m, ∑ Y : Fin r → Fin m, rawCoefficient A
          (fun q => Fin.append P X (σ.symm q)) (fun q => Fin.append Q Y (τ.symm q)))*B P Q := by
  classical
  let e (ρ : Equiv.Perm (Fin (j+r))) :
      ((Fin j → Fin m) × (Fin r → Fin m)) ≃ (Fin (j+r) → Fin m) :=
    (Fin.appendEquiv j r).trans (Equiv.arrowCongr ρ (Equiv.refl (Fin m)))
  have he (ρ : Equiv.Perm (Fin (j+r))) (P : Fin j → Fin m) (X : Fin r → Fin m) :
      e ρ (P,X)=(fun q => Fin.append P X (ρ.symm q)) := rfl
  have hhead (ρ : Equiv.Perm (Fin (j+r))) (P : Fin j → Fin m) (X : Fin r → Fin m) :
      (fun q => (e ρ (P,X)) (ρ (Fin.castAdd r q)))=P := by
    funext q
    simp only [he,Equiv.symm_apply_apply,Fin.append_left]
  rw [raw_coefficient_pair_sum A (fun S T => B
    (fun q => S (σ (Fin.castAdd r q))) (fun q => T (τ (Fin.castAdd r q))))]
  rw [← Equiv.sum_comp (e σ)]
  simp only [Fintype.sum_prod_type]
  conv_lhs => enter [2,P,2,X]; rw [← Equiv.sum_comp (e τ)]
  simp only [Fintype.sum_prod_type]
  simp_rw [hhead,he]
  apply sum_congr rfl
  intro P hP
  rw [sum_comm]
  simp only [sum_mul]

/-- For a normalized array `a`, the pairing of `coefficientAvoidance a R V` with a test `B` of `j`
of its `j + r` coordinates equals the sum over `P, Q` of `B P Q` times the sum of the raw
coefficients of `a` with the `r` omitted coordinates placed on the prefixes `R` and `V`. -/
theorem coefficientAvoidance_all_marginal_pairing {s j r n : ℕ}
    (a : CoefficientArray (j+r) n) (ha : IsNormalizedArray (j+r) a)
    (R V : OrderedTuple s n) (σ τ : Equiv.Perm (Fin (j+r)))
    (B : (Fin j → Fin (n-s)) → (Fin j → Fin (n-s)) → ℝ) :
    (∑ S : OrderedTuple (j+r) (n-s), ∑ T : OrderedTuple (j+r) (n-s),
      coefficientAvoidance a R V S T*
        B (fun q => S.val (σ (Fin.castAdd r q))) (fun q => T.val (τ (Fin.castAdd r q)))) =
      ∑ P : Fin j → Fin (n-s), ∑ Q : Fin j → Fin (n-s),
        (∑ X : Fin r → Fin s, ∑ Y : Fin r → Fin s, rawCoefficient a
          (fun q => Fin.append (fun i => orderedTupleEmbeddingComplement ⟨R.val,R.property⟩ (P i))
            (fun i => R.val (X i)) (σ.symm q))
          (fun q => Fin.append (fun i => orderedTupleEmbeddingComplement ⟨V.val,V.property⟩ (Q i))
            (fun i => V.val (Y i)) (τ.symm q)))*B P Q := by
  classical
  rw [raw_coefficient_coordinate_split_pairing]
  apply sum_congr rfl
  intro P hP
  apply sum_congr rfl
  intro Q hQ
  apply congrArg (fun z : ℝ => z*B P Q)
  simp_rw [rawCoefficient_coefficientAvoidance]
  have hmap (U : Fin (n-s) → Fin n) (Z : Fin j → Fin (n-s)) (T : Fin r → Fin (n-s)) :
      (fun q => U (Fin.append Z T q)) = Fin.append (fun i => U (Z i)) (fun i => U (T i)) := by
    funext q
    refine Fin.addCases (fun i => ?_) (fun i => ?_) q <;>
      simp only [Fin.append_left,Fin.append_right]
  have hcast {p q : ℕ} (he : p=q) (c : CoefficientArray q n) (hc : IsNormalizedArray q c) :
      IsNormalizedArray p (fun S T => c (orderedTupleCast he S) (orderedTupleCast he T)) := by
    cases he
    exact hc
  let a0 : CoefficientArray (0+(j+r)) n :=
    fun S T => a (orderedTupleCast (Nat.zero_add (j+r)) S) (orderedTupleCast (Nat.zero_add (j+r)) T)
  have hh := normalized_permuted_tail_sum_complements (h := 0) a0
    (hcast (Nat.zero_add (j+r)) a ha) Fin.elim0 Fin.elim0 σ τ
    (fun i => orderedTupleEmbeddingComplement ⟨R.val,R.property⟩ (P i))
    (fun i => orderedTupleEmbeddingComplement ⟨V.val,V.property⟩ (Q i)) R V
  dsimp only [a0] at hh
  have hcancel (i : Fin (j+r)) :
      Fin.cast (Nat.zero_add (j+r)) (Fin.cast (Nat.zero_add (j+r)).symm i)=i := by
    apply Fin.ext
    rfl
  simp only [rawCoefficient_cast,Fin.append_left_nil,Function.comp_apply,
    hcancel] at hh
  convert hh using 1
  apply sum_congr rfl
  intro X hX
  apply sum_congr rfl
  intro Y hY
  congr 1
  · exact congrArg (fun f : (Fin (j+r) → Fin n) => fun q => f (σ.symm q))
      (hmap (orderedTupleEmbeddingComplement ⟨R.val,R.property⟩) P X)
  · exact congrArg (fun f : (Fin (j+r) → Fin n) => fun q => f (τ.symm q))
      (hmap (orderedTupleEmbeddingComplement ⟨V.val,V.property⟩) Q Y)

/-- The squared pairing of `coefficientAvoidance a R V` with a degree-`j` array `b` read on `j`
of the `j + r` coordinates (reordered by `σ, τ`) is at most `s^(2r) ‖a‖² ‖b‖²`, for normalized
`a`. -/
theorem coefficientAvoidance_split_test_sq_le {s j r n : ℕ}
    (a : CoefficientArray (j+r) n) (ha : IsNormalizedArray (j+r) a)
    (R V : OrderedTuple s n) (σ τ : Equiv.Perm (Fin (j+r))) (b : CoefficientArray j (n-s)) :
    (∑ S : OrderedTuple (j+r) (n-s), ∑ T : OrderedTuple (j+r) (n-s),
      coefficientAvoidance a R V S T*rawCoefficient b
        (fun q => S.val (σ (Fin.castAdd r q))) (fun q => T.val (τ (Fin.castAdd r q))))^2 ≤
      (s : ℝ)^(2*r)*(∑ S : OrderedTuple (j+r) n, ∑ T : OrderedTuple (j+r) n, a S T^2)*
        ∑ P : OrderedTuple j (n-s), ∑ Q : OrderedTuple j (n-s), b P Q^2 := by
  classical
  let U : Fin (n-s) → Fin n := orderedTupleEmbeddingComplement ⟨R.val,R.property⟩
  let W : Fin (n-s) → Fin n := orderedTupleEmbeddingComplement ⟨V.val,V.property⟩
  let C (P Q : Fin j → Fin (n-s)) (X Y : Fin r → Fin s) : ℝ := rawCoefficient a
    (fun q => Fin.append (fun i => U (P i)) (fun i => R.val (X i)) (σ.symm q))
    (fun q => Fin.append (fun i => W (Q i)) (fun i => V.val (Y i)) (τ.symm q))
  let M (P Q : Fin j → Fin (n-s)) : ℝ := ∑ X : Fin r → Fin s, ∑ Y : Fin r → Fin s, C P Q X Y
  have hinj (A : OrderedTuple s n) (ρ : Equiv.Perm (Fin (j+r))) :
      Function.Injective (fun z : (Fin j → Fin (n-s)) × (Fin r → Fin s) =>
        fun q => Fin.append (fun i => orderedTupleEmbeddingComplement ⟨A.val,A.property⟩ (z.1 i))
          (fun i => A.val (z.2 i)) (ρ.symm q)) := by
    intro z z' hz
    apply Prod.ext
    · funext i
      apply (orderedTupleEmbeddingComplement ⟨A.val,A.property⟩).injective
      have hv := congrFun hz (ρ (Fin.castAdd r i))
      simpa only [Equiv.symm_apply_apply,Fin.append_left] using hv
    · funext i
      apply A.property
      have hv := congrFun hz (ρ (Fin.natAdd j i))
      simpa only [Equiv.symm_apply_apply,Fin.append_right] using hv
  have hmass : (∑ P : Fin j → Fin (n-s), ∑ Q : Fin j → Fin (n-s),
      ∑ X : Fin r → Fin s, ∑ Y : Fin r → Fin s, C P Q X Y^2) ≤
      ∑ S : OrderedTuple (j+r) n, ∑ T : OrderedTuple (j+r) n, a S T^2 := by
    let Z := ((Fin j → Fin (n-s)) × (Fin j → Fin (n-s))) ×
      ((Fin r → Fin s) × (Fin r → Fin s))
    let Y := (Fin (j+r) → Fin n) × (Fin (j+r) → Fin n)
    let f : Z → Y := fun z =>
      ((fun q => Fin.append (fun i => U (z.1.1 i)) (fun i => R.val (z.2.1 i)) (σ.symm q)),
       (fun q => Fin.append (fun i => W (z.1.2 i)) (fun i => V.val (z.2.2 i)) (τ.symm q)))
    have hf : Function.Injective f := by
      intro z z' hz
      have hs := @hinj R σ (z.1.1,z.2.1) (z'.1.1,z'.2.1) (congrArg Prod.fst hz)
      have ht := @hinj V τ (z.1.2,z.2.2) (z'.1.2,z'.2.2) (congrArg Prod.snd hz)
      obtain ⟨hP,hX⟩ := Prod.mk.inj hs
      obtain ⟨hQ,hY⟩ := Prod.mk.inj ht
      exact Prod.ext (Prod.ext hP hQ) (Prod.ext hX hY)
    have hh := sum_le_sum_of_injOn (s := (univ : Finset Z)) (t := (univ : Finset Y))
      (f := fun z => C z.1.1 z.1.2 z.2.1 z.2.2^2)
      (g := fun ST => rawCoefficient a ST.1 ST.2^2) f
      (fun x hx y hy hxy => hf hxy) (subset_univ _)
      (by intro z hz; exact le_rfl) (by intro ST hST hnot; positivity)
    simp only [Z,Y,Fintype.sum_prod_type] at hh
    exact hh.trans_eq (raw_coefficient_square_sum a)
  have hpoint (P Q : Fin j → Fin (n-s)) : (M P Q)^2 ≤
      (s : ℝ)^(2*r)*∑ X : Fin r → Fin s, ∑ Y : Fin r → Fin s, C P Q X Y^2 := by
    let Z := (Fin r → Fin s) × (Fin r → Fin s)
    have hcard : (Fintype.card Z : ℝ)=(s : ℝ)^(2*r) := by
      simp only [Z,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow]
      rw [← pow_add]
      congr 1
      omega
    have hh := sum_mul_sq_le_sq_mul_sq (univ : Finset Z) (fun z => C P Q z.1 z.2) (fun _ => (1 : ℝ))
    simp only [mul_one,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,hcard] at hh
    simpa only [M,Z,Fintype.sum_prod_type,mul_comm] using hh
  have hMsq : (∑ P : Fin j → Fin (n-s), ∑ Q : Fin j → Fin (n-s), (M P Q)^2) ≤
      (s : ℝ)^(2*r)*(∑ S : OrderedTuple (j+r) n, ∑ T : OrderedTuple (j+r) n, a S T^2) := by
    have hh : (∑ P : Fin j → Fin (n-s), ∑ Q : Fin j → Fin (n-s), (M P Q)^2) ≤
        ∑ P : Fin j → Fin (n-s), ∑ Q : Fin j → Fin (n-s),
          (s : ℝ)^(2*r)*∑ X : Fin r → Fin s, ∑ Y : Fin r → Fin s, C P Q X Y^2 :=
      sum_le_sum (fun P hP => sum_le_sum (fun Q hQ => hpoint P Q))
    simp only [← mul_sum] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hmass (by positivity))
  have hpair := coefficientAvoidance_all_marginal_pairing a ha R V σ τ (rawCoefficient b)
  rw [hpair]
  change (∑ P : Fin j → Fin (n-s), ∑ Q : Fin j → Fin (n-s), M P Q*rawCoefficient b P Q)^2 ≤ _
  have hcs := sum_mul_sq_le_sq_mul_sq
    (univ : Finset ((Fin j → Fin (n-s)) × (Fin j → Fin (n-s))))
    (fun z => M z.1 z.2) (fun z => rawCoefficient b z.1 z.2)
  simp only [Fintype.sum_prod_type] at hcs
  rw [raw_coefficient_square_sum b] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_right hMsq (by positivity))

/-- `coefficientAvoidance_split_test_sq_le` for arbitrary coordinate maps `I J : Fin j → Fin (j+r)`;
when either map is not injective the pairing vanishes. -/
theorem coefficientAvoidance_coordinate_sq_le {s j r n : ℕ}
    (a : CoefficientArray (j+r) n) (ha : IsNormalizedArray (j+r) a)
    (R V : OrderedTuple s n) (b : CoefficientArray j (n-s)) (I J : Fin j → Fin (j+r)) :
    (∑ S : OrderedTuple (j+r) (n-s), ∑ T : OrderedTuple (j+r) (n-s),
      coefficientAvoidance a R V S T*rawCoefficient b (fun q => S.val (I q)) (fun q => T.val (J q)))^2 ≤
      (s : ℝ)^(2*r)*(∑ S : OrderedTuple (j+r) n, ∑ T : OrderedTuple (j+r) n, a S T^2)*
        ∑ P : OrderedTuple j (n-s), ∑ Q : OrderedTuple j (n-s), b P Q^2 := by
  classical
  by_cases hI : Function.Injective I
  · by_cases hJ : Function.Injective J
    · obtain ⟨σ,hσ⟩ := ForMathlib.exists_coordinate_permutation I hI
      obtain ⟨τ,hτ⟩ := ForMathlib.exists_coordinate_permutation J hJ
      have hh := coefficientAvoidance_split_test_sq_le a ha R V σ τ b
      simpa only [hσ,hτ] using hh
    · have hbad (T : OrderedTuple (j+r) (n-s)) : ¬Function.Injective (fun q => T.val (J q)) :=
        fun h => hJ (by intro i l hil; exact h (congrArg T.val hil))
      have hz (S T : OrderedTuple (j+r) (n-s)) : rawCoefficient b (fun q => S.val (I q)) (fun q => T.val (J q))=0 := by
        by_cases hS : Function.Injective (fun q => S.val (I q)) <;>
          simp only [rawCoefficient,hS,hbad T,dite_true,dite_false]
      simp only [hz,mul_zero,sum_const_zero,zero_pow (by decide : 2 ≠ 0)]
      positivity
  · have hbad (S : OrderedTuple (j+r) (n-s)) : ¬Function.Injective (fun q => S.val (I q)) :=
      fun h => hI (by intro i l hil; exact h (congrArg S.val hil))
    simp only [rawCoefficient,dite_eq_right (hbad _),mul_zero,sum_const_zero,zero_pow (by decide : 2 ≠ 0)]
    positivity

end Slice.SymmetricGroup
