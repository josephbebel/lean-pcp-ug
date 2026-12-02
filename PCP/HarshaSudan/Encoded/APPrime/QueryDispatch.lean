import PCP.HarshaSudan.Encoded.APPrimeSource.NodeQuery
import PCP.HarshaSudan.Encoded.APPrime.FrontierQueryDispatch
import PCP.HarshaSudan.Encoded.APPrimeSource.MatrixQuery
import PCP.HarshaSudan.Encoded.APPrimeSource.UpdateQuery

/-!
# Dispatching the `GapPCS` questions

`sourceGapPCSQueryProgram` takes the encoded source, a point rank and a unary query index and
emits the corresponding question of the constraint `C_x`.  The query indices are ordered as the
`mm + 4` node questions, the six matrix images, the `(mm + 2)·2^e` coordinate/grid updates, and
finally one unused question.  The program is in `FP`, and the lemmas
`sourceGapPCSQueryProgram_node`, `_matrix`, `_update` and `_unused` identify its output on each
range of indices.
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial

open UniqueGames.DKKMS PCP.HarshaSudan


/-- Selects the `k`-th matrix query `sourceMatrixQueryProgram C scale u k`, where `k < 6` is the
length of the first component.  The input is `wirePair unaryMatrixSlot (wirePair source pointRank)`. -/
noncomputable def sourceMatrixByIndexProgram (C scale u : ℕ) (z : List Bool) : List Bool :=
  let slot := (UniqueGames.DKKMS.wirePairPrefix z).length
  sourceMatrixQueryProgram C scale u ⟨min slot 5, by omega⟩ (UniqueGames.DKKMS.wirePairSuffix z)

theorem sourceMatrixByIndexProgram_slot (C scale u : ℕ)
    (k : Fin 6) (slot input : List Bool) (hslot : slot.length = k.val) :
    sourceMatrixByIndexProgram C scale u (UniqueGames.DKKMS.wirePair slot input) =
      sourceMatrixQueryProgram C scale u k input := by
  simp only [sourceMatrixByIndexProgram, UniqueGames.DKKMS.wirePairPrefix_wirePair,
    UniqueGames.DKKMS.wirePairSuffix_wirePair, hslot]
  congr 1
  exact Fin.ext (Nat.min_eq_left (by omega))

/-- The `GapPCS` question with a given unary index at a given point rank.  The input is
`wirePair source (wirePair pointRank queryIndex)`; indices below `mm + 4` are node questions, the next six
are matrix questions, the next `(mm + 2)·|H|` are coordinate/grid updates (coordinate
`index / |H|`, grid element `index mod |H|`, after the offset), and all larger indices give the
unused question, answered as node question `0`. -/
noncomputable def sourceGapPCSQueryProgram (C scale u : ℕ) (z : List Bool) : List Bool :=
  let source := UniqueGames.DKKMS.wirePairPrefix z
  let pointRank := UniqueGames.DKKMS.wirePairPrefix (UniqueGames.DKKMS.wirePairSuffix z)
  let index := UniqueGames.DKKMS.wirePairSuffix (UniqueGames.DKKMS.wirePairSuffix z)
  let mm := sourceMMProgram C scale (sourceSizeRuler source)
  let dim := mm ++ [false, false]
  let nodeEnd := mm ++ [false, false, false, false]
  let matrixEnd := nodeEnd ++ List.replicate 6 false
  let graph := graphSourceSearchInput C scale u (UniqueGames.DKKMS.wirePair source [])
  let inner := UniqueGames.DKKMS.wirePairPrefix (UniqueGames.DKKMS.wirePairSuffix (UniqueGames.DKKMS.wirePairSuffix (UniqueGames.DKKMS.wirePairPrefix (UniqueGames.DKKMS.wirePairPrefix graph))))
  let h := orderRulerProgram (UniqueGames.DKKMS.wirePair inner (sourceCapProgram C scale source))
  let gridEnd := matrixEnd ++ List.replicate (dim.length * h.length) false
  let offset := index.drop matrixEnd.length
  if index.length < nodeEnd.length then
    sourceNodeQueryProgram C scale u
      (UniqueGames.DKKMS.wirePair source (UniqueGames.DKKMS.wirePair pointRank (List.replicate index.length true)))
  else if index.length < matrixEnd.length then
    sourceMatrixByIndexProgram C scale u
      (UniqueGames.DKKMS.wirePair (index.drop nodeEnd.length) (UniqueGames.DKKMS.wirePair source pointRank))
  else if index.length < gridEnd.length then
    sourceUpdateQueryProgram C scale u
      (UniqueGames.DKKMS.wirePair source (UniqueGames.DKKMS.wirePair pointRank
        (UniqueGames.DKKMS.wirePair (List.replicate (offset.length / h.length) false)
          (List.replicate (offset.length % h.length) true))))
  else sourceNodeQueryProgram C scale u (UniqueGames.DKKMS.wirePair source (UniqueGames.DKKMS.wirePair pointRank []))

attribute [local irreducible] sourceNodeQueryProgram sourceMatrixByIndexProgram
  sourceUpdateQueryProgram sourceMatrixQueryProgram sourceMMProgram graphSourceSearchInput

theorem frontierSourceGapPCSQuery_eq_legacy (C scale u : ℕ) (source rank index : List Bool)
    (he : 0 < (sourceEProgram C scale (sourceSizeRuler source)).length) (hu : 0 < u)
    (hc : 2 ^ (sourceEProgram C scale (sourceSizeRuler source)).length ≤
      (sourceCapProgram C scale source).length) :
    frontierSourceGapPCSQuery C scale u source rank.length index.length =
      sourceGapPCSQueryProgram C scale u (UniqueGames.DKKMS.wirePair source (UniqueGames.DKKMS.wirePair rank index)) := by
  obtain ⟨hg, _, _, _, hcap⟩ := frontierQuerySourceGeometry_eq_legacy C scale u source he hu hc
  let m := frontierSourceMM C scale (frontierTotalSourceSize source)
  let grid := 2 ^ (frontierSourceModuli C scale u source).2.length
  have hm : (sourceMMProgram C scale (sourceSizeRuler source)).length = m := by
    simp [m, frontierSourceMM, frontierTotalSourceSize_eq_decode, sourceMMProgram_length]
  have hslot (k : Fin 6) :
      frontierSourceMatrixByIndex C scale u source rank.length k.val =
        frontierSourceMatrixQuery C scale u k source rank.length := by
    unfold frontierSourceMatrixByIndex
    fin_cases k <;> rfl
  unfold frontierSourceGapPCSQuery sourceGapPCSQueryProgram
  simp only [wirePairPrefix_wirePair, wirePairSuffix_wirePair, hg, hm, min_eq_right hcap,
    orderRulerProgram_replicate _ _ hcap, List.length_append,
    List.length_replicate]
  change (if index.length < m + 4 then _ else if index.length < m + 4 + 6 then _
    else if index.length - (m + 4 + 6) < (m + 2) * grid then _ else _) = _
  have hgrid (i : ℕ) : i < m + 4 + 6 + (m + 2) * grid ↔
      i - (m + 4 + 6) < (m + 2) * grid := by
    have : 0 < (m + 2) * grid := by unfold grid; positivity
    omega
  simp only [List.length_cons, List.length_nil, Nat.zero_add,
    show (1 + 1 + 1 + 1 : ℕ) = 4 by rfl, show (1 + 1 : ℕ) = 2 by rfl]
  by_cases hn : index.length < m + 4
  · simp only [if_pos hn]
    simpa only [List.length_replicate] using
      frontierSourceNodeQuery_eq_legacy C scale u source
      rank (List.replicate index.length true) he hu hc
  simp only [if_neg hn]
  by_cases hm' : index.length < m + 4 + 6
  · simp only [if_pos hm']
    let k : Fin 6 := ⟨index.length - (m + 4), by omega⟩
    rw [sourceMatrixByIndexProgram_slot C scale u k _ _ (by simp [k, hm])]
    have h := frontierSourceMatrixQuery_eq_legacy C scale u k source rank he hu hc
    erw [← h]
    change frontierSourceMatrixByIndex C scale u source rank.length k.val = _
    exact hslot k
  simp only [if_neg hm']
  by_cases hu' : index.length - (m + 4 + 6) < (m + 2) * grid
  · have ht := (hgrid index.length).mpr hu'
    dsimp only [grid] at ht
    simp only [if_pos hu', if_pos ht]
    let offset := index.length - (m + 4 + 6)
    have hq := frontierSourceUpdateQuery_eq_legacy C scale u source rank
      (List.replicate (offset % grid) true) (offset / grid) he hu hc
      (by simp only [List.length_replicate]; exact Nat.mod_lt _ (by unfold grid; positivity))
    simpa only [offset, grid,
      wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate, List.length_drop] using hq
  · have ht := mt (hgrid index.length).mp hu'
    dsimp only [grid] at ht
    simp only [if_neg hu', if_neg ht]
    exact frontierSourceNodeQuery_eq_legacy C scale u source rank [] he hu hc

attribute [local irreducible] orderRulerProgram

/-- A query index `j < mm + 4` gives the `j`-th node question. -/
theorem sourceGapPCSQueryProgram_node (C scale u : ℕ) (source rank : List Bool)
    (mm : ℕ)
    (hmm : mm = Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) /
        (scale * Nat.clog 2 (Nat.clog 2
          (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))))
    (j : Fin (mm + 4)) :
    sourceGapPCSQueryProgram C scale u
      (UniqueGames.DKKMS.wirePair source (UniqueGames.DKKMS.wirePair rank (List.replicate j.val false))) =
      sourceNodeQueryProgram C scale u
        (UniqueGames.DKKMS.wirePair source (UniqueGames.DKKMS.wirePair rank (List.replicate j.val true))) := by
  have hm : (sourceMMProgram C scale (sourceSizeRuler source)).length = mm := by
    rw [sourceMMProgram_length, sourceSizeRuler_length]
    exact hmm.symm
  simp only [sourceGapPCSQueryProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  rw [if_pos (by simp only [List.length_replicate, List.length_append,
    List.length_cons, List.length_nil, hm]; exact j.isLt)]
  simp only [List.length_replicate]

/-- The query index `mm + 4 + k` gives the `k`-th matrix question. -/
theorem sourceGapPCSQueryProgram_matrix (C scale u : ℕ) (source rank : List Bool)
    (mm : ℕ)
    (hmm : mm = Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) /
        (scale * Nat.clog 2 (Nat.clog 2
          (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))))
    (k : Fin 6) :
    sourceGapPCSQueryProgram C scale u
      (UniqueGames.DKKMS.wirePair source (UniqueGames.DKKMS.wirePair rank (List.replicate (mm + 4 + k.val) false))) =
      sourceMatrixQueryProgram C scale u k (UniqueGames.DKKMS.wirePair source rank) := by
  have hm : (sourceMMProgram C scale (sourceSizeRuler source)).length = mm := by
    rw [sourceMMProgram_length, sourceSizeRuler_length]
    exact hmm.symm
  simp only [sourceGapPCSQueryProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  rw [if_neg (by simp only [List.length_replicate, List.length_append,
    List.length_cons, List.length_nil, hm]; omega),
    if_pos (by simp only [List.length_replicate, List.length_append,
      List.length_cons, List.length_nil, hm]; have hk := k.isLt; omega)]
  apply sourceMatrixByIndexProgram_slot C scale u k
  simp [hm]

/-- Under the block schedule for the source, the iteration bound `orderRulerProgram` computes
from the selected inner field is the zero word of length `2^e = |H|`, one entry per grid
element. -/
theorem sourceQueryInnerRuler_reflect (C scale u : ℕ)
    (source : List Bool) (mm e : ℕ) [NeZero mm]
    (hmm : mm = Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) /
        (scale * Nat.clog 2 (Nat.clog 2
          (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))))
    (he : e = (Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) + (mm - 1)) / mm)
    (hepos : 0 < e) (hupos : 0 < u)
    (hroute : 2 ^ e ≤ 2 ^ (scale + 1) *
      (Nat.clog 2 (C * PCP.threeSATSize
        (PCP.DHK.EncodedThreeSAT.decode source))) ^ scale)
    (hQ : 1 < C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source))
    (hpad : mm * e < Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) + mm) :
    let graph := graphSourceSearchInput C scale u (UniqueGames.DKKMS.wirePair source [])
    let inner := UniqueGames.DKKMS.wirePairPrefix (UniqueGames.DKKMS.wirePairSuffix (UniqueGames.DKKMS.wirePairSuffix (UniqueGames.DKKMS.wirePairPrefix (UniqueGames.DKKMS.wirePairPrefix graph))))
    orderRulerProgram (UniqueGames.DKKMS.wirePair inner (sourceCapProgram C scale source)) =
      List.replicate (2 ^ e) false := by
  obtain ⟨inner, outer, hirr, horr, hroot, hfuel, hgraph⟩ :=
    graphSourceSearchInput_reflect C scale u source [] mm e
      hmm he hepos hupos hroute hQ hpad
  have hcap := sourceCapProgram_covers C scale e source hroute
  simp only [hgraph, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  rw [orderRulerProgram_replicate (List.ofFn inner)
    (sourceCapProgram C scale source) (by simpa using hcap)]
  simp

set_option maxHeartbeats 800000 in
/-- The query index `mm + 10 + l + 2^e·j` gives the update question for coordinate `j` and grid
element `l`. -/
theorem sourceGapPCSQueryProgram_update (C scale u : ℕ)
    (source rank : List Bool) (mm e : ℕ) [NeZero mm]
    (hmm : mm = Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) /
        (scale * Nat.clog 2 (Nat.clog 2
          (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))))
    (he : e = (Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) + (mm - 1)) / mm)
    (hepos : 0 < e) (hupos : 0 < u)
    (hroute : 2 ^ e ≤ 2 ^ (scale + 1) *
      (Nat.clog 2 (C * PCP.threeSATSize
        (PCP.DHK.EncodedThreeSAT.decode source))) ^ scale)
    (hQ : 1 < C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source))
    (hpad : mm * e < Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) + mm)
    (j : Fin (mm + 2)) (l : Fin (2 ^ e)) :
    sourceGapPCSQueryProgram C scale u
      (UniqueGames.DKKMS.wirePair source (UniqueGames.DKKMS.wirePair rank
        (List.replicate (mm + 4 + 6 + (l.val + 2 ^ e * j.val)) false))) =
      sourceUpdateQueryProgram C scale u
        (UniqueGames.DKKMS.wirePair source (UniqueGames.DKKMS.wirePair rank
          (UniqueGames.DKKMS.wirePair (List.replicate j.val false) (List.replicate l.val true)))) := by
  have hm : (sourceMMProgram C scale (sourceSizeRuler source)).length = mm := by
    rw [sourceMMProgram_length, sourceSizeRuler_length]
    exact hmm.symm
  have hH := sourceQueryInnerRuler_reflect C scale u source mm e
    hmm he hepos hupos hroute hQ hpad
  simp only [sourceGapPCSQueryProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  rw [if_neg (by
      simp only [List.length_replicate, List.length_append,
        List.length_cons, List.length_nil, hm]
      omega),
    if_neg (by
      simp only [List.length_replicate, List.length_append,
        List.length_cons, List.length_nil, hm]
      omega),
    if_pos (by
      simp only [List.length_replicate, List.length_append,
        List.length_cons, List.length_nil, hm, hH]
      have hj := j.isLt
      have hl := l.isLt
      have hmul := Nat.mul_le_mul_left (2 ^ e)
        (show j.val + 1 ≤ mm + 2 by omega)
      rw [Nat.mul_succ] at hmul
      rw [Nat.mul_comm (mm + 2) (2 ^ e)]
      omega)]
  have hlen : (sourceMMProgram C scale (sourceSizeRuler source) ++
      [false, false, false, false] ++ List.replicate 6 false).length =
      mm + 4 + 6 := by
    simp only [List.length_append, List.length_cons, List.length_nil,
      List.length_replicate, hm]
  have hdrop :
      (List.replicate (mm + 4 + 6 + (l.val + 2 ^ e * j.val)) false).drop
        (sourceMMProgram C scale (sourceSizeRuler source) ++
          [false, false, false, false] ++ List.replicate 6 false).length =
      List.replicate (l.val + 2 ^ e * j.val) false := by
    rw [hlen, List.drop_replicate]
    simp only [Nat.add_sub_cancel_left]
  have hHL := congrArg List.length hH
  simp only [List.length_replicate] at hHL
  have hp : 0 < (List.replicate (2 ^ e) false).length := by simp
  rw [← hH] at hp
  apply congrArg (sourceUpdateQueryProgram C scale u)
  apply congrArg (wirePair source)
  apply congrArg (wirePair rank)
  apply congrArg₂ wirePair
  · rw [hdrop]
    apply congrArg (fun n => List.replicate n false)
    simp only [List.length_replicate, hHL]
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt l.isLt]
    omega
  · rw [hdrop]
    simp only [List.length_replicate, hHL]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt l.isLt]

/-- The final query index `mm + 10 + (mm + 2)·2^e` gives the node question with empty index
(node `0`). -/
theorem sourceGapPCSQueryProgram_unused (C scale u : ℕ) (source rank : List Bool) (mm e : ℕ) [NeZero mm]
    (hmm : mm = Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) /
        (scale * Nat.clog 2 (Nat.clog 2
          (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)))))
    (he : e = (Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) + (mm - 1)) / mm)
    (hepos : 0 < e) (hupos : 0 < u)
    (hroute : 2 ^ e ≤ 2 ^ (scale + 1) *
      (Nat.clog 2 (C * PCP.threeSATSize
        (PCP.DHK.EncodedThreeSAT.decode source))) ^ scale)
    (hQ : 1 < C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source))
    (hpad : mm * e < Nat.clog 2
      (C * PCP.threeSATSize (PCP.DHK.EncodedThreeSAT.decode source)) + mm) :
    sourceGapPCSQueryProgram C scale u
      (UniqueGames.DKKMS.wirePair source (UniqueGames.DKKMS.wirePair rank
        (List.replicate (mm + 4 + 6 + (mm + 2) * 2 ^ e) false))) =
      sourceNodeQueryProgram C scale u (UniqueGames.DKKMS.wirePair source (UniqueGames.DKKMS.wirePair rank [])) := by
  have hm : (sourceMMProgram C scale (sourceSizeRuler source)).length = mm := by
    rw [sourceMMProgram_length, sourceSizeRuler_length]
    exact hmm.symm
  have hH := sourceQueryInnerRuler_reflect C scale u source mm e
    hmm he hepos hupos hroute hQ hpad
  simp only [sourceGapPCSQueryProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  rw [if_neg (by
      simp only [List.length_replicate, List.length_append,
        List.length_cons, List.length_nil, hm]
      omega),
    if_neg (by
      simp only [List.length_replicate, List.length_append,
        List.length_cons, List.length_nil, hm]
      omega),
    if_neg (by
      simp only [hH]
      simp [List.length_append, hm]
      omega)]


end BinaryPolynomial
end
end PCP.HarshaSudan
