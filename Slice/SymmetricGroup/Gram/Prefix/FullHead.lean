import Slice.SymmetricGroup.Gram.Prefix.Parts
import Slice.SymmetricGroup.CoefficientRestriction
import Slice.SymmetricGroup.GramLowerBound

/-!
# Fixed-head parts with the whole prefix as head

When the head has the same size `h` as the prefix, the fixed-head part
`coefficientPrefixPart a R V` of a coordinate-symmetric array is `C(h+t, h) · h!` times the
coefficient slice `coefficientRestriction a R V` (`coefficientPrefixPart_full_head_eq`), and it is
normalized when `a` is (`isNormalizedArray_full_head_part`). Consequently the analytic influence
of `a` at `R, V` is at most `t!` times the second moment of the representation of this part
(`permAnalyticInfluenceLayer_le_full_head_mean`). A head longer than the prefix gives the zero
array (`coefficientPrefixPart_eq_zero_of_lt`).
-/

open Finset
open scoped BigOperators
noncomputable section
namespace Slice.SymmetricGroup
open AnalyticContraction

/-- For a coordinate-symmetric array `a` and a prefix pair of size `h`, the fixed-head part with
head size `h` equals `C(h+t, h) · h!` times the slice `coefficientRestriction a R V`. -/
theorem coefficientPrefixPart_full_head_eq {h t n : ℕ}
    (a : CoefficientArray (h+t) n) (ha : IsCoordinateSymmetric a) (R V : OrderedTuple h n) :
    coefficientPrefixPart (h := h) (k := t) a R V =
      (((h+t).choose h : ℝ)*(Nat.factorial h : ℝ)) • coefficientRestriction a R V := by
  classical
  let e : {I : Fin h → Fin h // Function.Injective I} ≃ Equiv.Perm (Fin h) :=
    { toFun := fun I => Equiv.ofBijective I.val ⟨I.property,Finite.surjective_of_injective I.property⟩
      invFun := fun σ => ⟨σ,σ.injective⟩
      left_inv := fun I => Subtype.ext rfl
      right_inv := fun σ => by ext i; rfl }
  have hc : Fintype.card {I : Fin h → Fin h // Function.Injective I}=Nat.factorial h := by
    rw [Fintype.card_congr e,Fintype.card_perm,Fintype.card_fin]
  funext S T
  have hraw : rawCoefficient a
      (Fin.append R.val (fun i => orderedTupleEmbeddingComplement ⟨R.val,R.property⟩ (S.val i)))
      (Fin.append V.val (fun i => orderedTupleEmbeddingComplement ⟨V.val,V.property⟩ (T.val i))) =
        coefficientRestriction a R V S T := by
    have hh := rawCoefficient_coefficientRestriction a R V S.val T.val
    rw [rawCoefficient,dite_eq_left S.property,dite_eq_left T.property] at hh
    exact hh.symm
  have hterm (I : Fin h → Fin h) : rawCoefficient a
      (Fin.append (fun i => R.val (I i)) (fun i => orderedTupleEmbeddingComplement ⟨R.val,R.property⟩ (S.val i)))
      (Fin.append (fun i => V.val (I i)) (fun i => orderedTupleEmbeddingComplement ⟨V.val,V.property⟩ (T.val i))) =
        if Function.Injective I then coefficientRestriction a R V S T else 0 := by
    by_cases hi : Function.Injective I
    · rw [ite_eq_left hi]
      let σ : Equiv.Perm (Fin h) := Equiv.ofBijective I ⟨hi,Finite.surjective_of_injective hi⟩
      let τ : Equiv.Perm (Fin (h+t)) :=
        finSumFinEquiv.symm.trans ((Equiv.sumCongr σ (Equiv.refl (Fin t))).trans finSumFinEquiv)
      have htuple (A : OrderedTuple h n) (P : OrderedTuple t (n-h)) :
          (fun q => Fin.append A.val
            (fun i => orderedTupleEmbeddingComplement ⟨A.val,A.property⟩ (P.val i)) (τ q)) =
          Fin.append (fun i => A.val (I i))
            (fun i => orderedTupleEmbeddingComplement ⟨A.val,A.property⟩ (P.val i)) := by
        funext q
        refine Fin.addCases (fun i => ?_) (fun i => ?_) q <;> simp [τ,σ]
        rfl
      have hh := rawCoefficient_reindex a ha τ
        (Fin.append R.val (fun i => orderedTupleEmbeddingComplement ⟨R.val,R.property⟩ (S.val i)))
        (Fin.append V.val (fun i => orderedTupleEmbeddingComplement ⟨V.val,V.property⟩ (T.val i)))
      rw [htuple,htuple] at hh
      exact hh.trans hraw
    · have hbad : ¬Function.Injective
          (Fin.append (fun i => R.val (I i)) (fun i => orderedTupleEmbeddingComplement ⟨R.val,R.property⟩ (S.val i))) := by
        intro hh
        apply hi
        intro i j hij
        apply (Fin.append_injective_iff.mp hh).1
        exact congrArg R.val hij
      simp only [rawCoefficient,dite_eq_right hbad,ite_eq_right hi]
  have hcount : (∑ I : Fin h → Fin h, if Function.Injective I then coefficientRestriction a R V S T else 0) =
      (Nat.factorial h : ℝ)*coefficientRestriction a R V S T := by
    have hh : (∑ I ∈ (univ : Finset (Fin h → Fin h)).filter Function.Injective,
        coefficientRestriction a R V S T) =
        ∑ I : {I : Fin h → Fin h // Function.Injective I}, coefficientRestriction a R V S T :=
      sum_subtype (s := (univ : Finset (Fin h → Fin h)).filter Function.Injective)
        (by simp) (fun _ => coefficientRestriction a R V S T)
    rw [sum_filter] at hh
    simpa only [sum_const,card_univ,nsmul_eq_mul,hc] using hh
  simp only [coefficientPrefixPart,hterm,hcount,Pi.smul_apply,smul_eq_mul]
  ring

/-- With the whole prefix as head, the fixed-head part of a normalized array is normalized on the
`n - h` remaining points. -/
theorem isNormalizedArray_full_head_part {h t n : ℕ}
    (a : CoefficientArray (h+t) n) (ha : IsNormalizedArray (h+t) a) (R V : OrderedTuple h n) :
    IsNormalizedArray t (coefficientPrefixPart (h := h) (k := t) a R V) := by
  rw [coefficientPrefixPart_full_head_eq a (isCoordinateSymmetric_of_isNormalizedArray a ha) R V]
  have hb := isNormalizedArray_coefficientRestriction a ha R V
  cases t with
  | zero => trivial
  | succ t =>
    refine ⟨?_,?_,isCoordinateSymmetric_smul _ hb.coordinateSymmetric⟩
    · intro r S T
      simp only [Pi.smul_apply,smul_eq_mul,← mul_sum,hb.source r S T,mul_zero]
    · intro r S T
      simp only [Pi.smul_apply,smul_eq_mul,← mul_sum,hb.target r S T,mul_zero]

/-- For normalized `a` of degree `h + t`, `h < n` and `h + t ≤ n`, the analytic influence
`permAnalyticInfluenceLayer a R V` at a prefix pair of size `h` is at most `t!` times the second
moment of `coefficientRepresentation (coefficientPrefixPart a R V)`. -/
theorem permAnalyticInfluenceLayer_le_full_head_mean {h t n : ℕ}
    (hn : h<n) (ht : h+t ≤ n)
    (a : CoefficientArray (h+t) n) (ha : IsNormalizedArray (h+t) a) (R V : OrderedTuple h n) :
    permAnalyticInfluenceLayer (Nat.le_add_right h t) a R V ≤
      (Nat.factorial t : ℝ)*
        ((∑ π : Equiv.Perm (Fin (n-h)),
          coefficientRepresentation (coefficientPrefixPart (h := h) (k := t) a R V) π^2)/
          (Fintype.card (Equiv.Perm (Fin (n-h))) : ℝ)) := by
  classical
  let C : ℝ := ((h+t).choose h : ℝ)*(Nat.factorial h : ℝ)
  let M : ℝ := ∑ P : OrderedTuple t (n-h), ∑ Q : OrderedTuple t (n-h), coefficientRestriction a R V P Q^2
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hm : (0 : ℝ) < ((n-h : ℕ) : ℝ) := by exact_mod_cast (show 0<n-h by omega)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hpow : (((n-h : ℕ) : ℝ)^t) ≤ (n : ℝ)^t :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.sub_le n h) t
  have hC : C*(Nat.factorial t : ℝ)=(Nat.factorial (h+t) : ℝ) := by
    dsimp only [C]
    exact_mod_cast (by simpa only [Nat.add_sub_cancel_left] using
      Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right h t))
  have hmass : (∑ P : OrderedTuple t (n-h), ∑ Q : OrderedTuple t (n-h),
      coefficientPrefixPart (h := h) (k := t) a R V P Q^2)=C^2*M := by
    rw [coefficientPrefixPart_full_head_eq a (isCoordinateSymmetric_of_isNormalizedArray a ha) R V]
    simp only [Pi.smul_apply,smul_eq_mul,mul_pow,← mul_sum]
    dsimp only [C,M]
    ring
  have henergy := coefficient_energy_le_factorial_mean (by omega : t ≤ n-h)
    (coefficientPrefixPart (h := h) (k := t) a R V) (isNormalizedArray_full_head_part a ha R V)
  rw [permAnalyticInfluenceLayer_coefficientRestriction_sum]
  change ((Nat.factorial (h+t) : ℝ)^2/(n : ℝ)^t)*M ≤ _
  calc
    _ ≤ ((Nat.factorial (h+t) : ℝ)^2/((n-h : ℕ) : ℝ)^t)*M := by
      gcongr
    _ = ((Nat.factorial t : ℝ)^2/((n-h : ℕ) : ℝ)^t)*
        (∑ P : OrderedTuple t (n-h), ∑ Q : OrderedTuple t (n-h),
          coefficientPrefixPart (h := h) (k := t) a R V P Q^2) := by
      rw [hmass,← hC]
      ring
    _ ≤ _ := henergy

/-- A fixed-head part whose head size `h` exceeds the prefix size `s` is zero: every head map
`Fin h → Fin s` repeats a value, so all its raw coefficients vanish. -/
theorem coefficientPrefixPart_eq_zero_of_lt {h t s n : ℕ} (hs : s<h)
    (a : CoefficientArray (h+t) n) (R V : OrderedTuple s n) :
    coefficientPrefixPart (h := h) (k := t) a R V=0 := by
  classical
  funext S T
  have hbad (I : Fin h → Fin s) : ¬Function.Injective
      (Fin.append (fun i => R.val (I i))
        (fun i => orderedTupleEmbeddingComplement ⟨R.val,R.property⟩ (S.val i))) := by
    intro hh
    have hi : Function.Injective I := by
      intro i j hij
      apply (Fin.append_injective_iff.mp hh).1
      exact congrArg R.val hij
    have hc := Fintype.card_le_of_injective I hi
    simp only [Fintype.card_fin] at hc
    omega
  simp only [coefficientPrefixPart,rawCoefficient,dite_eq_right (hbad _),
    sum_const_zero,mul_zero,Pi.zero_apply]

end Slice.SymmetricGroup
