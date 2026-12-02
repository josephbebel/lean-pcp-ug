import UniqueGames.KMS.Encoding.RowReduction
import UniqueGames.KMS.Encoding.FrontierSourceChecks
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

namespace UniqueGames.KMS.ComputationalEncoding

open ExecutableRowReduction Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- Clear a pivot coordinate by adding the pivot row over the Boolean field. -/
def frontierEliminateAt (p : ℕ) (pivot row : List Bool) : List Bool :=
  if row.getD p false then
    (List.range row.length).map fun i => Bool.xor (row.getD i false) (pivot.getD i false)
  else row

theorem frontierEliminateAt_computableInPolyTime :
    ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => frontierEliminateAt x.1 x.2.1 x.2.2)
      (encPair encUnary (encPair encBits encBits)) encBits := by
  let rest := encPair encBits encBits
  let input := encPair encUnary rest
  have hp := fst encUnary rest
  have hb := (snd encUnary rest).fst'
  have hr := (snd encUnary rest).snd'
  have hx := fst input encUnary
  have hi := snd input encUnary
  have hxor := bool_xor.comp
    ((bitsGetDWithInput (hr.comp hx) hi false).prod (bitsGetDWithInput (hb.comp hx) hi false))
  have hrow := mapToBitsWithInput (range.comp (length_bits.comp hr))
    (f := fun x i => Bool.xor (x.2.2.getD i false) (x.2.1.getD i false))
    (by simpa only [Function.comp_def] using hxor)
  apply ((bitsGetDWithInput hr hp false).ite hrow hr).of_enc_eq
  intro x
  simp only [frontierEliminateAt, Function.comp_def]

theorem frontierEliminateAt_eq (n : ℕ) (p : Fin n) (pivot row : BoolVector n) :
    frontierEliminateAt p.val (List.ofFn pivot) (List.ofFn row) =
      List.ofFn (eliminateAt p pivot row) := by
  have hget (f : BoolVector n) (i : Fin n) : (List.ofFn f).getD i.val false = f i := by
    have hi : i.val < (List.ofFn f).length := by simp
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    simp only [List.getElem_ofFn, Option.getD_some]
  unfold frontierEliminateAt eliminateAt
  rw [hget]
  split
  · apply List.ext_getElem
    · simp
    · intro i hi hj
      let j : Fin n := ⟨i, by simpa using hj⟩
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      change Bool.xor ((List.ofFn row).getD j.val false) ((List.ofFn pivot).getD j.val false) =
        xorVector row pivot j
      simp [xorVector]
  · rfl

@[simp] theorem frontierEliminateAt_length (p : ℕ) (pivot row : List Bool) :
    (frontierEliminateAt p pivot row).length = row.length := by
  unfold frontierEliminateAt
  split <;> simp

/-- Reduce a row against the retained pivots in order. -/
def frontierReduceAgainst (basis : List (ℕ × List Bool)) (row : List Bool) : List Bool :=
  basis.foldl (fun acc b => frontierEliminateAt b.1 b.2 acc) row

theorem frontierReduceAgainst_computableInPolyTime :
    ComputableInPolyTime (fun x : List (ℕ × List Bool) × List Bool => frontierReduceAgainst x.1 x.2)
      (encPair (encList (encPair encUnary encBits)) encBits) encBits := by
  let entry := encPair encUnary encBits
  have hstep := frontierEliminateAt_computableInPolyTime.comp
    ((snd encBits entry).fst'.prod ((snd encBits entry).snd'.prod (fst encBits entry)))
  exact foldl_of_bounded_growth (fst (encList entry) encBits) (snd (encList entry) encBits)
    (step := fun acc b => frontierEliminateAt b.1 b.2 acc)
    (by simpa only [Function.comp_def] using hstep) (growth := 0) (by
      intro acc b
      simp)

theorem frontierReduceAgainst_eq {n : ℕ} (basis : List (PivotRow n)) (row : BoolVector n) :
    frontierReduceAgainst (basis.map (fun b => (b.1.val, List.ofFn b.2))) (List.ofFn row) =
      List.ofFn (reduceAgainst basis row) := by
  induction basis generalizing row with
  | nil => rfl
  | cons b basis ih =>
    rcases b with ⟨p, pivot⟩
    simp only [frontierReduceAgainst, List.map_cons, List.foldl_cons, reduceAgainst,
      frontierEliminateAt_eq]
    exact ih _

/-- Insert the reduced row at its largest nonzero coordinate, clearing that coordinate in
the retained rows. A zero reduced row leaves the basis unchanged. -/
def frontierInsertPivot (basis : List (ℕ × List Bool)) (row : List Bool) :
    List (ℕ × List Bool) :=
  let reduced := frontierReduceAgainst basis row
  let offset := reduced.reverse.idxOf true
  if offset < reduced.length then
    let p := reduced.length - 1 - offset
    (p, reduced) :: basis.map (fun b => (b.1, frontierEliminateAt p reduced b.2))
  else basis

theorem frontierInsertPivot_computableInPolyTime :
    ComputableInPolyTime (fun x : List (ℕ × List Bool) × List Bool => frontierInsertPivot x.1 x.2)
      (encPair (encList (encPair encUnary encBits)) encBits)
      (encList (encPair encUnary encBits)) := by
  let entry := encPair encUnary encBits
  let input := encPair (encList entry) encBits
  have hb := fst (encList entry) encBits
  have hred := frontierReduceAgainst_computableInPolyTime
  have hlen := length_bits.comp hred
  have hoff := (idxOfWithInput bitsToList (const true)).comp (bitsReverse.comp hred)
  have hp := unary_sub' (unary_sub' hlen (const 1)) hoff
  have hx := fst input entry
  have he := snd input entry
  have hclear := frontierEliminateAt_computableInPolyTime.comp
    ((hp.comp hx).prod ((hred.comp hx).prod he.snd'))
  have hmap := mapWithInput hb
    (f := fun x b => (b.1, frontierEliminateAt
      ((frontierReduceAgainst x.1 x.2).length - 1 - (frontierReduceAgainst x.1 x.2).reverse.idxOf true)
      (frontierReduceAgainst x.1 x.2) b.2))
    (by simpa only [Function.comp_def] using he.fst'.prod hclear)
  have hins := (cons entry).comp ((hp.prod hred).prod hmap)
  apply ((unary_lt' hoff hlen).ite hins hb).of_enc_eq
  intro x
  simp only [entry, frontierInsertPivot, Function.comp_def, decide_eq_true_eq]

@[simp] theorem frontierReduceAgainst_length (basis : List (ℕ × List Bool)) (row : List Bool) :
    (frontierReduceAgainst basis row).length = row.length := by
  induction basis generalizing row with
  | nil => rfl
  | cons b basis ih =>
    simp only [frontierReduceAgainst, List.foldl_cons]
    exact (ih _).trans (frontierEliminateAt_length _ _ _)

theorem frontierInsertPivot_encodedLength (basis : List (ℕ × List Bool)) (row : List Bool) :
    (encList (encPair encUnary encBits) (frontierInsertPivot basis row)).length ≤
      (encList (encPair encUnary encBits) basis).length + (6 * row.length + 3) := by
  dsimp only [frontierInsertPivot]
  split
  · simp only [length_encList, List.map_cons, List.sum_cons, List.map_map, Function.comp_def,
      length_encPair, encUnary_apply, List.length_replicate, encBits, Function.Embedding.refl_apply,
      frontierReduceAgainst_length, frontierEliminateAt_length]
    omega
  · omega

/-- Reduce the given Boolean rows to the ordered pivot basis used by the colour maps. -/
def frontierPivotBasis (rows : List (List Bool)) : List (ℕ × List Bool) :=
  rows.foldl frontierInsertPivot []

theorem frontierPivotBasis_computableInPolyTime :
    ComputableInPolyTime frontierPivotBasis (encList encBits)
      (encList (encPair encUnary encBits)) := by
  let input := encList encBits
  let basis := encList (encPair encUnary encBits)
  have hstep := frontierInsertPivot_computableInPolyTime.comp
    ((fst (encPair input basis) encBits).snd'.prod (snd (encPair input basis) encBits))
  have hfold : ComputableInPolyTime (fun rows : List (List Bool) => rows.foldl frontierInsertPivot [])
      input basis := by
    apply foldlWith_of_bounded_growth (par := id) (step := fun _ => frontierInsertPivot)
      (id' (encIn := input)) (id' (encIn := input)) (const [])
      (by simpa only [Function.comp_def] using hstep)
      (growth := fun rows => 6 * (input rows).length + 3)
    · exact PolyBounded.of_forall_le 6 1 (by intro rows; simp; omega)
    · intro rows state row hmem
      have hlen : row.length ≤ (input rows).length := by
        have hsum := sum_length_le_length_encList encBits rows
        have hm : (encBits row).length ∈ rows.map (fun x => (encBits x).length) :=
          List.mem_map.mpr ⟨row, hmem, rfl⟩
        have hrow := List.single_le_sum (fun x _ => Nat.zero_le x) (encBits row).length hm
        exact hrow.trans hsum
      change (encList (encPair encUnary encBits) (frontierInsertPivot state row)).length ≤
        (encList (encPair encUnary encBits) state).length + (6 * (input rows).length + 3)
      exact (frontierInsertPivot_encodedLength state row).trans (by omega)
  exact hfold

/-- The number of pivots obtained by reducing the given Boolean rows. -/
def frontierPivotRank (rows : List (List Bool)) : ℕ :=
  (frontierPivotBasis rows).length

theorem frontierPivotRank_computableInPolyTime :
    ComputableInPolyTime frontierPivotRank (encList encBits) encUnary :=
  (length_list (encPair encUnary encBits)).comp frontierPivotBasis_computableInPolyTime

theorem firstTrue_eq_frontier {n : ℕ} (row : BoolVector n) :
    let i := (List.ofFn row).reverse.idxOf true
    (firstTrue? row).map Fin.val =
      if i < n then some (n - 1 - i) else none :=
  ForMathlib.BinaryRowReduction.firstTrue?_val_eq_reverse_idxOf row

theorem frontierInsertPivot_eq {n : ℕ} (basis : List (PivotRow n)) (row : BoolVector n) :
    frontierInsertPivot (basis.map (fun b => (b.1.val, List.ofFn b.2))) (List.ofFn row) =
      (insertPivotRow basis row).map (fun b => (b.1.val, List.ofFn b.2)) := by
  let reduced := reduceAgainst basis row
  let offset := (List.ofFn reduced).reverse.idxOf true
  have hp := firstTrue_eq_frontier reduced
  change (firstTrue? reduced).map Fin.val = (if offset < n then some (n - 1 - offset) else none) at hp
  unfold frontierInsertPivot insertPivotRow
  rw [frontierReduceAgainst_eq]
  simp only [List.length_ofFn]
  change (if offset < n then
      (n - 1 - offset, List.ofFn reduced) ::
        (basis.map (fun b => (b.1.val, List.ofFn b.2))).map
          (fun b => (b.1, frontierEliminateAt (n - 1 - offset) (List.ofFn reduced) b.2))
      else _) =
    (match firstTrue? reduced with
      | none => basis
      | some p => (p, reduced) :: clearPivot p reduced basis).map _
  cases hf : firstTrue? reduced with
  | none =>
    have hnot : ¬ offset < n := by
      intro h
      simp [hf, h] at hp
    simp [hnot]
  | some p =>
    have hlt : offset < n := by
      by_contra h
      simp [hf, h] at hp
    have hpos : p.val = n - 1 - offset := by simpa [hf, hlt] using hp
    simp only [hlt, ite_true, ← hpos, List.map_cons, clearPivot, List.map_map,
      Function.comp_def, frontierEliminateAt_eq]

theorem frontierPivotBasis_eq {n : ℕ} (rows : List (BoolVector n)) :
    frontierPivotBasis (rows.map List.ofFn) =
      (reduceRows rows).map (fun b => (b.1.val, List.ofFn b.2)) := by
  have hfold (basis : List (PivotRow n)) (rows : List (BoolVector n)) :
      (rows.map List.ofFn).foldl frontierInsertPivot (basis.map (fun b => (b.1.val, List.ofFn b.2))) =
        (rows.foldl insertPivotRow basis).map (fun b => (b.1.val, List.ofFn b.2)) := by
    induction rows generalizing basis with
    | nil => rfl
    | cons row rows ih =>
      simp only [List.map_cons, List.foldl_cons, frontierInsertPivot_eq]
      exact ih _
  exact hfold [] rows

theorem frontierPivotRank_eq {n : ℕ} (rows : List (BoolVector n)) :
    frontierPivotRank (rows.map List.ofFn) = pivotRank rows := by
  simp only [frontierPivotRank, frontierPivotBasis_eq, List.length_map, pivotRank]

end UniqueGames.KMS.ComputationalEncoding
