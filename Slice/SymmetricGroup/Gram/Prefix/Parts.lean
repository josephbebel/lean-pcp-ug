import Slice.SymmetricGroup.Gram.CubicPrefix

/-!
# Fixed-head coefficient arrays

For an array `a` of degree `h + k` on `n` points and a prefix pair `R, V` of size `s`, the
fixed-head part `coefficientPrefixPart a R V` is the degree-`k` array on the `n - s` remaining
points obtained by placing the first `h` coordinates on matched prefix pairs `R (I i), V (I i)`
and the last `k` on the complements, summed over `I : Fin h → Fin s` (collisions contribute
zero). This file gives its raw coefficients, its representation, and shows that it inherits
coordinate symmetry.
-/

noncomputable section

namespace Slice.SymmetricGroup
open Finset AnalyticContraction
open scoped BigOperators

/-- The fixed-head part of `a` of head size `h`: the degree-`k` array on `n - s` points whose
`(S, T)` entry is `C(h+k, h) ∑_{I : Fin h → Fin s} raw a (R ∘ I ++ ι_R ∘ S, V ∘ I ++ ι_V ∘ T)`,
where `ι_R, ι_V` are the order embeddings of `Fin (n-s)` onto the complements of `R` and `V`. -/
def coefficientPrefixPart {s h k n : ℕ} (a : CoefficientArray (h+k) n)
    (R V : OrderedTuple s n) : CoefficientArray k (n-s) := fun S T =>
  ((h+k).choose h : ℝ)*∑ I : Fin h → Fin s, rawCoefficient a
    (Fin.append (fun r => R.val (I r)) (fun r => orderedTupleEmbeddingComplement ⟨R.val,R.property⟩ (S.val r)))
    (Fin.append (fun r => V.val (I r)) (fun r => orderedTupleEmbeddingComplement ⟨V.val,V.property⟩ (T.val r)))

theorem rawCoefficient_coefficientPrefixPart {s h k n : ℕ} (a : CoefficientArray (h+k) n)
    (R V : OrderedTuple s n) (S T : Fin k → Fin (n-s)) :
    rawCoefficient (coefficientPrefixPart a R V) S T =
      ((h+k).choose h : ℝ)*∑ I : Fin h → Fin s, rawCoefficient a
        (Fin.append (fun r => R.val (I r)) (fun r => orderedTupleEmbeddingComplement ⟨R.val,R.property⟩ (S r)))
        (Fin.append (fun r => V.val (I r)) (fun r => orderedTupleEmbeddingComplement ⟨V.val,V.property⟩ (T r))) := by
  classical
  have hbad (A : OrderedTuple s n) (I : Fin h → Fin s) (P : Fin k → Fin (n-s)) (hP : ¬Function.Injective P) :
      ¬Function.Injective (Fin.append (fun r => A.val (I r))
        (fun r => orderedTupleEmbeddingComplement ⟨A.val,A.property⟩ (P r))) := by
    intro hh
    apply hP
    intro i j hij
    have he : (Fin.natAdd h i : Fin (h+k))=Fin.natAdd h j := by
      apply hh
      simpa only [Fin.append_right] using congrArg (orderedTupleEmbeddingComplement ⟨A.val,A.property⟩) hij
    have hv := congrArg Fin.val he
    simp only [Fin.val_natAdd] at hv
    exact Fin.ext (by omega)
  by_cases hS : Function.Injective S <;> by_cases hT : Function.Injective T
  · rw [rawCoefficient,dite_eq_left hS,dite_eq_left hT]
    rfl
  · rw [rawCoefficient,dite_eq_left hS,dite_eq_right hT]
    symm
    suffices (∑ I : Fin h → Fin s, rawCoefficient a
      (Fin.append (fun r => R.val (I r)) (fun r => orderedTupleEmbeddingComplement ⟨R.val,R.property⟩ (S r)))
      (Fin.append (fun r => V.val (I r)) (fun r => orderedTupleEmbeddingComplement ⟨V.val,V.property⟩ (T r))))=0 by rw [this,mul_zero]
    apply sum_eq_zero
    intro I hI
    by_cases hh : Function.Injective (Fin.append (fun r => R.val (I r))
      (fun r => orderedTupleEmbeddingComplement ⟨R.val,R.property⟩ (S r))) <;>
      simp only [rawCoefficient,hh,hbad V I T hT,dite_true,dite_false]
  · rw [rawCoefficient,dite_eq_right hS]
    simp only [rawCoefficient,dite_eq_right (hbad R _ S hS),sum_const_zero,mul_zero]
  · rw [rawCoefficient,dite_eq_right hS]
    simp only [rawCoefficient,dite_eq_right (hbad R _ S hS),sum_const_zero,mul_zero]

theorem coefficientPrefixPart_representation {s h k n : ℕ} (a : CoefficientArray (h+k) n)
    (R V : OrderedTuple s n) (π : Equiv.Perm (Fin (n-s))) :
    coefficientRepresentation (coefficientPrefixPart a R V) π =
      ((h+k).choose h : ℝ)*∑ I : Fin h → Fin s, ∑ S : Fin k → Fin (n-s), rawCoefficient a
        (Fin.append (fun r => R.val (I r)) (fun r => orderedTupleEmbeddingComplement ⟨R.val,R.property⟩ (S r)))
        (Fin.append (fun r => V.val (I r)) (fun r => orderedTupleEmbeddingComplement ⟨V.val,V.property⟩ (π (S r)))) := by
  rw [coefficientRepresentation_raw_source_sum]
  simp_rw [rawCoefficient_coefficientPrefixPart]
  rw [← mul_sum,sum_comm]

theorem isCoordinateSymmetric_coefficientPrefixPart {s h k n : ℕ}
    (a : CoefficientArray (h+k) n) (ha : IsCoordinateSymmetric a) (R V : OrderedTuple s n) :
    IsCoordinateSymmetric (coefficientPrefixPart a R V) := by
  intro σ S T
  let τ : Equiv.Perm (Fin (h+k)) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl (Fin h)) σ).trans finSumFinEquiv)
  have htuple (A : OrderedTuple s n) (I : Fin h → Fin s) (P : OrderedTuple k (n-s)) :
      (fun q => Fin.append (fun r => A.val (I r))
        (fun r => orderedTupleEmbeddingComplement ⟨A.val,A.property⟩ (P.val r)) (τ q)) =
      Fin.append (fun r => A.val (I r))
        (fun r => orderedTupleEmbeddingComplement ⟨A.val,A.property⟩ ((orderedTupleReindex σ P).val r)) := by
    funext q
    refine Fin.addCases (fun r => ?_) (fun r => ?_) q <;>
      simp [τ,orderedTupleReindex]
  unfold coefficientPrefixPart
  apply congrArg (fun x : ℝ => ((h+k).choose h : ℝ)*x)
  apply sum_congr rfl
  intro I hI
  have hh := rawCoefficient_reindex a ha τ
    (Fin.append (fun r => R.val (I r)) (fun r => orderedTupleEmbeddingComplement ⟨R.val,R.property⟩ (S.val r)))
    (Fin.append (fun r => V.val (I r)) (fun r => orderedTupleEmbeddingComplement ⟨V.val,V.property⟩ (T.val r)))
  rw [htuple,htuple] at hh
  exact hh

end Slice.SymmetricGroup
