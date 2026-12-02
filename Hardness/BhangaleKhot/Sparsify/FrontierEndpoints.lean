import Hardness.BhangaleKhot.Sparsify.FrontierLookup

namespace Hardness.BhangaleKhot.Sparsify

open UniqueGames.DKKMS BhangaleKhot.Poly.Apps Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime
open scoped BigOperators

/-- Read the vertex in column `j` of the selected constraint's tuple. -/
def frontierTupleVertex (w : List Bool) (c j : ℕ) : ℕ :=
  unaryVectorEntry (wirePairPrefix (wirePairSuffix^[4] w)) (c * frontierTupleSize 3 w + j)

theorem frontierTupleVertex_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    {w : X → List Bool} {c j : X → ℕ} (hw : ComputableInPolyTime w enc encBits)
    (hc : ComputableInPolyTime c enc encUnary) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => frontierTupleVertex (w x) (c x) (j x)) enc encUnary :=
  unaryVectorEntry_computableInPolyTime
    (wirePairPrefix_computableInPolyTime.comp
      ((iterate_wirePairSuffix_computableInPolyTime 4).comp hw))
    (unary_add' (unary_mul' hc ((frontierTupleSize_computableInPolyTime 3).comp hw)) hj)

theorem frontierTupleVertex_encode (T : WeightedTupleInstance) (c : Fin T.nC) (j : Fin T.k) :
    frontierTupleVertex (weightedTupleEncoding.encode T) c.val j.val = (T.vtx c j).val := by
  simp only [frontierTupleVertex, frontierTupleSize, weightedTupleEncoding,
    WeightedTupleInstance.encode, Function.iterate_succ_apply, Function.iterate_zero_apply,
    wirePairSuffix_wirePair, wirePairPrefix_wirePair, length_unary]
  have h := unaryVectorEntry_unaryVec (WeightedTupleInstance.flat T.tup) (finProdFinEquiv (c, j))
  simpa [finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm,
    WeightedTupleInstance.flat, WeightedTupleInstance.vtx] using h

/-- Recover the number of copies for vertex `v`. -/
def frontierVertexCopies (P : Params) (w : List Bool) (v : ℕ) : ℕ :=
  (P.R * frontierTupleSize 0 w) * unaryVectorEntry (wirePairPrefix (wirePairSuffix w)) v + 1

/-- Recover the offset of the block of copies for vertex `v`. -/
def frontierVertexOffset (P : Params) (w : List Bool) (v : ℕ) : ℕ :=
  (P.R * frontierTupleSize 0 w) * unaryVectorPrefixSum (wirePairPrefix (wirePairSuffix w)) v + v

theorem frontierVertexBlocks_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    (P : Params) {w : X → List Bool} {v : X → ℕ} (hw : ComputableInPolyTime w enc encBits)
    (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime (fun x => frontierVertexCopies P (w x) (v x)) enc encUnary ∧
    ComputableInPolyTime (fun x => frontierVertexOffset P (w x) (v x)) enc encUnary := by
  have hvm := wirePairPrefix_computableInPolyTime.comp (wirePairSuffix_computableInPolyTime.comp hw)
  have hK := unary_mul' (const P.R) ((frontierTupleSize_computableInPolyTime 0).comp hw)
  exact ⟨unary_add' (unary_mul' hK (unaryVectorEntry_computableInPolyTime hvm hv)) (const 1),
    unary_add' (unary_mul' hK (unaryVectorPrefixSum_computableInPolyTime hvm hv)) hv⟩

theorem frontierVertexCopies_encode (P : Params) (T : WeightedTupleInstance) (v : Fin T.nV) :
    frontierVertexCopies P (weightedTupleEncoding.encode T) v.val = copies P T v := by
  simp [frontierVertexCopies, frontierTupleSize, weightedTupleEncoding,
    WeightedTupleInstance.encode, unaryVectorEntry_unaryVec, copies, blowK]

theorem frontierVertexOffset_encode (P : Params) (T : WeightedTupleInstance) (v : Fin T.nV) :
    frontierVertexOffset P (weightedTupleEncoding.encode T) v.val = offset P T v.val := by
  simp only [frontierVertexOffset, frontierTupleSize, weightedTupleEncoding,
    WeightedTupleInstance.encode, Function.iterate_zero_apply, wirePairSuffix_wirePair,
    wirePairPrefix_wirePair, length_unary,
    unaryVectorPrefixSum_unaryVec T.vmult v.val v.isLt.le, offset, Finset.mul_sum]
  calc
    _ = ∑ i ∈ Finset.range v.val,
        (P.R * T.nV * (if h : i < T.nV then T.vmult ⟨i, h⟩ else 0) + 1) := by
      simp [Finset.sum_add_distrib]
    _ = _ := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have h : i < T.nV := (Finset.mem_range.mp hi).trans v.isLt
      simp [copiesN, h, copies, blowK]

/-- Compute one endpoint of a sampled edge, including the copy selected by its coin slot. -/
def frontierSampleEndpoint (P : Params) (j : ℕ) (w ρ : List Bool) (t : ℕ) : ℕ :=
  let v := frontierTupleVertex w (frontierSampleConstraint P w ρ t) j
  frontierVertexOffset P w v +
    frontierSampleResidue P (j + 1) w ρ t (frontierVertexCopies P w v)

theorem frontierSampleEndpoint_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    (P : Params) (j : ℕ) {w ρ : X → List Bool} {t : X → ℕ}
    (hw : ComputableInPolyTime w enc encBits) (hρ : ComputableInPolyTime ρ enc encBits)
    (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun x => frontierSampleEndpoint P j (w x) (ρ x) (t x)) enc encUnary := by
  have hv := frontierTupleVertex_computableInPolyTime hw
    (frontierSampleConstraint_computableInPolyTime P hw hρ ht) (const j)
  obtain ⟨hcopies, hoffset⟩ := frontierVertexBlocks_computableInPolyTime P hw hv
  exact unary_add' hoffset (frontierSampleResidue_computableInPolyTime P (j + 1) hw hρ ht hcopies)

theorem frontierSampleEndpoint_encode (P : Params) (T : WeightedTupleInstance)
    (hk : T.k = 2) (ρ : List Bool) (t : Fin (nSamples P T)) (j : Bool) :
    frontierSampleEndpoint P j.toNat (weightedTupleEncoding.encode T) ρ t.val =
      sIdx P hk (coinsOf P T ρ) t j := by
  let c := selC T (coinsOf P T ρ t 0)
  let k : Fin T.k := ⟨j.toNat, by rw [hk]; cases j <;> decide⟩
  let s : Fin 3 := ⟨j.toNat + 1, by cases j <;> decide⟩
  have hv := frontierTupleVertex_encode T c k
  have hs := frontierSampleResidue_encode P T ρ t s (copies_pos P T (T.vtx c k))
  unfold frontierSampleEndpoint
  rw [frontierSampleConstraint_encode, hv]
  dsimp only
  rw [frontierVertexOffset_encode, frontierVertexCopies_encode,
    show j.toNat + 1 = s.val from rfl, hs]
  cases j <;> simp only [sIdx, Bool.false_eq_true, ite_false, ite_true, vOf_val] <;> rfl

end Hardness.BhangaleKhot.Sparsify
