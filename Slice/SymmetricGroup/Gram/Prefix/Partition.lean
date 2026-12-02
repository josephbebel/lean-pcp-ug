import ForMathlib.Data.Fintype.TuplePartition
import Slice.SymmetricGroup.Gram.Prefix.Parts

/-!
# Splitting a restricted representation into fixed-head parts

For a coordinate-symmetric array `a` of degree `d`, the restriction of
`coefficientRepresentation a` to the permutations extending a prefix `R ↦ V` is the sum over
`h ≤ d` of the representations of the fixed-head parts `coefficientPrefixPart a R V` with `h`
coordinates on the prefix (`coefficientRepresentation_prefix_parts`). Coordinate symmetry accounts
for the `C(d, h)` placements of those coordinates.
-/

noncomputable section

namespace Slice.SymmetricGroup
open Finset AnalyticContraction
open scoped BigOperators

open ForMathlib

theorem rawCoefficient_cast {p q n : ℕ} (h : p=q) (a : CoefficientArray q n)
    (S T : Fin p → Fin n) :
    rawCoefficient (fun U V => a (orderedTupleCast h U) (orderedTupleCast h V)) S T =
      rawCoefficient a (fun i => S (Fin.cast h.symm i)) (fun i => T (Fin.cast h.symm i)) := by
  cases h
  rfl

/-- For coordinate-symmetric `a` of degree `d`,
`coefficientRepresentation a (prefixExtendPermutation R V π)` is the sum over `h ≤ d` of the
representations at `π` of the fixed-head parts with head size `h` (with `a` reindexed along
`h + (d - h) = d`). -/
theorem coefficientRepresentation_prefix_parts {d s n : ℕ} (a : CoefficientArray d n)
    (ha : IsCoordinateSymmetric a) (R V : OrderedTuple s n) (π : Equiv.Perm (Fin (n-s))) :
    coefficientRepresentation a (prefixExtendPermutation R V π) =
      ∑ h : Fin (d+1),
        let hd : h.val+(d-h.val)=d := Nat.add_sub_of_le (Nat.le_of_lt_succ h.isLt)
        coefficientRepresentation (coefficientPrefixPart (h := h.val) (k := d-h.val)
          (fun S T => a (orderedTupleCast hd S) (orderedTupleCast hd T)) R V) π := by
  classical
  let ρ := prefixExtendPermutation R V π
  let f : (Fin d → Fin s ⊕ Fin (n-s)) → ℝ := fun x =>
    rawCoefficient a (fun i => orderedTupleSumEquiv R (x i))
      (fun i => ρ (orderedTupleSumEquiv R (x i)))
  have hsym (σ : Equiv.Perm (Fin d)) (x : Fin d → Fin s ⊕ Fin (n-s)) :
      f (fun i => x (σ i))=f x :=
    rawCoefficient_reindex a ha σ (fun i => orderedTupleSumEquiv R (x i))
      (fun i => ρ (orderedTupleSumEquiv R (x i)))
  have hsum : coefficientRepresentation a ρ=∑ x : Fin d → Fin s ⊕ Fin (n-s), f x := by
    rw [coefficientRepresentation_raw_source_sum]
    exact ((Equiv.arrowCongr (Equiv.refl (Fin d)) (orderedTupleSumEquiv R)).sum_comp
      (fun S : Fin d → Fin n => rawCoefficient a S (fun i => ρ (S i)))).symm
  rw [hsum,sum_symmetric_tuple_sum f hsym]
  apply sum_congr rfl
  intro h hh
  dsimp only
  rw [coefficientPrefixPart_representation]
  conv_rhs =>
    arg 1
    rw [Nat.add_sub_of_le (Nat.le_of_lt_succ h.isLt)]
  apply congrArg (fun z : ℝ => (d.choose h.val : ℝ)*z)
  apply sum_congr rfl
  intro I hI
  apply sum_congr rfl
  intro S hS
  rw [rawCoefficient_cast]
  dsimp only [f]
  congr 1
  · funext q
    let hd : h.val+(d-h.val)=d := Nat.add_sub_of_le (Nat.le_of_lt_succ h.isLt)
    obtain ⟨t,rfl⟩ := (finCongr hd).surjective q
    refine Fin.addCases (fun r => ?_) (fun r => ?_) t
    · simp [tupleHeadTail,Fin.append_left,orderedTupleSumEquiv_inl]
    · simp [tupleHeadTail,Fin.append_right,orderedTupleSumEquiv_inr]
  · funext q
    let hd : h.val+(d-h.val)=d := Nat.add_sub_of_le (Nat.le_of_lt_succ h.isLt)
    obtain ⟨t,rfl⟩ := (finCongr hd).surjective q
    refine Fin.addCases (fun r => ?_) (fun r => ?_) t
    · simp [tupleHeadTail,Fin.append_left,orderedTupleSumEquiv_inl,ρ,prefixExtendPermutation_prefix]
    · simp [tupleHeadTail,Fin.append_right,orderedTupleSumEquiv_inr,ρ,prefixExtendPermutation_complement]

end Slice.SymmetricGroup
