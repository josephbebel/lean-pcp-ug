import PCP.Dinur.GameMembership.OneHot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-!
# Polynomial-time addressing of dense tables

Polynomial-time reading of cells and rows of dense assignment and constraint tables in row-major
order, and the language of tables with exactly one true bit per row.
-/

namespace PCP.Dinur
section

open UniqueGames.DKKMS
open UniqueGames.DKKMS in
/-- The bit at a row-major table address, with all coordinates supplied in unary. -/
def gameTableCellCheck (z : List Bool) : Bool :=
  let table := wirePairPrefix z
  let address := wirePairSuffix z
  bitAt (wirePairPrefix table)
    ((wirePairPrefix address).length * (wirePairSuffix table).length +
      (wirePairSuffix address).length)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem gameTableCellCheck_computableInPolyTime :
    ComputableInPolyTime gameTableCellCheck encBits encBool := by
  have hprefix := wirePairPrefix_computableInPolyTime
  have hsuffix := wirePairSuffix_computableInPolyTime
  have hrow := length_bits.comp (hprefix.comp hsuffix)
  have hwidth := length_bits.comp (hsuffix.comp hprefix)
  have hcol := length_bits.comp (hsuffix.comp hsuffix)
  have hlookup := bitsGetElem? (hprefix.comp hprefix) (unary_add' (unary_mul' hrow hwidth) hcol)
  exact optionGetDWithInput hlookup (const false)

/-- The legacy flag carries the result of the table check in its length. -/
def gameTableCellFlag (z : List Bool) : List Bool :=
  if gameTableCellCheck z then [false] else []

/-- The address reader agrees with row-major indexing for literal nested pairs. -/
theorem gameTableCellFlag_pair_iff (table width row col : List Bool) :
    gameTableCellFlag (wirePair (wirePair table width) (wirePair row col)) = [false] ↔
      UniqueGames.DKKMS.bitAt table (row.length * width.length + col.length) = true := by
  simp only [gameTableCellFlag, gameTableCellCheck,
    UniqueGames.DKKMS.wirePairPrefix_wirePair, UniqueGames.DKKMS.wirePairSuffix_wirePair]
  cases UniqueGames.DKKMS.bitAt table (row.length * width.length + col.length) <;> simp

/-- The local table bit test is decidable in polynomial time. -/
noncomputable def gameTableCellLanguage : Set (List Bool) :=
  {z | gameTableCellFlag z = [false]}

/-- Extract the contiguous row selected by a unary row index. -/
def gameRowSlice (z : List Bool) : List Bool :=
  let fields := UniqueGames.DKKMS.wirePairPrefix z
  let table := UniqueGames.DKKMS.wirePairPrefix fields
  let width := (UniqueGames.DKKMS.wirePairSuffix fields).length
  let row := (UniqueGames.DKKMS.wirePairSuffix z).length
  (table.drop (row * width)).take width

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem gameRowSlice_computableInPolyTime :
    ComputableInPolyTime gameRowSlice encBits encBits := by
  have hfields := wirePairPrefix_computableInPolyTime
  have htable := wirePairPrefix_computableInPolyTime.comp hfields
  have hwidth := length_bits.comp (wirePairSuffix_computableInPolyTime.comp hfields)
  have hrow := length_bits.comp wirePairSuffix_computableInPolyTime
  exact bitsTakeWithInput (bitsDropWithInput htable (unary_mul' hrow hwidth)) hwidth

theorem gameRowSlice_pair (table width row : List Bool) :
    gameRowSlice (wirePair (wirePair table width) row) =
      (table.drop (row.length * width.length)).take width.length := by
  simp [gameRowSlice]

/-- A row slice reads exactly the corresponding cells of the dense table. -/
theorem gameRowSlice_bitAt (table : List Bool) (width row col : ℕ)
    (hcol : col < width) :
    UniqueGames.DKKMS.bitAt ((table.drop (row * width)).take width) col =
      UniqueGames.DKKMS.bitAt table (row * width + col) := by
  simp only [UniqueGames.DKKMS.bitAt, List.getD]
  rw [List.getElem?_take_of_lt hcol, List.getElem?_drop]

/-- Read the bit of an extracted row at a unary column index; the flag is `[false]` exactly
when that bit is `true`. -/
def gameRowBit (z : List Bool) : List Bool :=
  if UniqueGames.DKKMS.bitAt (wirePairPrefix z) (wirePairSuffix z).length then [false] else []

/-- The pairs `(row, j)` (with `j` in unary) such that bit `j` of `row` is `true`. -/
noncomputable def gameRowBitLanguage : Set (List Bool) :=
  {z | gameRowBit z = [false]}

/-- The triples `((row, i), j)` (indices in unary) such that bit `j` of `row` is not `true` or
`j = i`. -/
noncomputable def gameRowUniqueQuery : Set (List Bool) :=
  {z | gameRowBit (wirePair (wirePairPrefix (wirePairPrefix z)) (wirePairSuffix z)) ≠ [false] ∨
    wirePairSuffix (wirePairPrefix z) = wirePairSuffix z}

/-- The pairs `(row, i)` (with `i` in unary) such that every true bit of `row` is at position
`i`. -/
noncomputable def gameRowUniqueForI : Set (List Bool) :=
  {z | ∀ j < (wirePairPrefix z).length,
    wirePair z (List.replicate j true) ∈ gameRowUniqueQuery}

/-- The rows with exactly one true bit: some position `i` holds `true` and every true bit is at
`i`. -/
noncomputable def gameRowOneLanguage : Set (List Bool) :=
  {row | ∃ i < row.length,
    wirePair row (List.replicate i true) ∈
      gameRowBitLanguage ∩ gameRowUniqueForI}

theorem gameRowBit_pair_iff (row : List Bool) (i : ℕ) :
    gameRowBit (wirePair row (List.replicate i true)) = [false] ↔
      UniqueGames.DKKMS.bitAt row i = true := by
  simp only [gameRowBit, wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate]
  cases UniqueGames.DKKMS.bitAt row i <;> simp

theorem gameRowOneLanguage_iff (row : List Bool) :
    row ∈ gameRowOneLanguage ↔
      ∃! i : Fin row.length, UniqueGames.DKKMS.bitAt row i = true := by
  simp only [gameRowOneLanguage, Set.mem_ofPred_eq, Set.mem_inter_iff,
    gameRowBitLanguage, gameRowUniqueForI, gameRowUniqueQuery,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, hi, hbit, hall⟩
    refine ⟨⟨i, hi⟩, (gameRowBit_pair_iff row i).mp hbit, ?_⟩
    intro j hj
    have hq := hall j.val (by simpa only [wirePairPrefix_wirePair] using j.isLt)
    simp only [wirePairPrefix_wirePair, wirePairSuffix_wirePair] at hq
    rcases hq with hfalse | heq
    · exact False.elim (hfalse ((gameRowBit_pair_iff row j.val).mpr hj))
    · apply Fin.ext
      have hlen : i = j.val := by
        have h := congrArg List.length heq
        simpa using h
      exact hlen.symm
  · rintro ⟨i, hi, huniq⟩
    refine ⟨i.val, i.isLt, (gameRowBit_pair_iff row i.val).mpr hi, ?_⟩
    intro j hj
    simp only [wirePairPrefix_wirePair, wirePairSuffix_wirePair]
    by_cases hbit : UniqueGames.DKKMS.bitAt row j = true
    · right
      have heq := huniq ⟨j, by simpa only [wirePairPrefix_wirePair] using hj⟩ hbit
      have hval := congrArg Fin.val heq
      simp only at hval
      rw [hval]
    · left
      intro hflag
      exact hbit ((gameRowBit_pair_iff row j).mp hflag)

theorem gameRowOneLanguage_iff_count (row : List Bool) :
    row ∈ gameRowOneLanguage ↔ row.count true = 1 := by
  classical
  let indices := (Finset.univ : Finset (Fin row.length)).filter
    fun i : Fin row.length => UniqueGames.DKKMS.bitAt row i = true
  have hrow : List.ofFn (fun i : Fin row.length => UniqueGames.DKKMS.bitAt row i) = row := by
    refine (congrArg List.ofFn (funext fun i => ?_)).trans (List.ofFn_get row)
    simp [UniqueGames.DKKMS.bitAt, List.getD]
  have hcount : row.count true = indices.card := by
    conv_lhs => rw [← hrow]
    rw [List.ofFn_eq_map, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
    simp [indices, Finset.card, Finset.filter_val, Finset.val_univ_fin, Function.comp_def]
  rw [hcount, Finset.card_eq_one_iff_existsUnique, gameRowOneLanguage_iff]
  simp [indices]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem gameRowOneCheck_computableInPolyTime :
    ComputableInPolyTime (fun row : List Bool => decide (row.count true = 1)) encBits encBool :=
  decide_eq' (bitsCountWithInput id' (const true)) (const (encOut := encUnary) 1)

theorem gameRowSlice_length (bits : List Bool) (n s i : ℕ)
    (hlen : bits.length = n * s) (hi : i < n) :
    ((bits.drop (i * s)).take s).length = s := by
  simp only [List.length_take, List.length_drop, hlen]
  have h := Nat.mul_le_mul_right s (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at h
  omega

theorem gameRowSlice_finBit (bits : List Bool) {n s : ℕ}
    (a : Fin n) (α : Fin s) :
    UniqueGames.DKKMS.bitAt ((bits.drop (a.val * s)).take s) α.val =
      UniqueGames.DKKMS.bitAt bits (finProdFinEquiv (a, α)) := by
  rw [gameRowSlice_bitAt bits s a.val α.val α.isLt]
  congr 1
  simp [finProdFinEquiv, Nat.add_comm, Nat.mul_comm]

theorem oneHotRows_iff_rowScan (n s : ℕ) (bits : List Bool) :
    OneHotRows n s bits ↔
      bits.length = n * s ∧
      ∀ i < n, (bits.drop (i * s)).take s ∈ gameRowOneLanguage := by
  constructor
  · rintro ⟨hlen, hrows⟩
    refine ⟨hlen, ?_⟩
    intro i hi
    rw [gameRowOneLanguage_iff]
    have hrowlen := gameRowSlice_length bits n s i hlen hi
    rw [hrowlen]
    obtain ⟨α, hα, huniq⟩ := hrows ⟨i, hi⟩
    refine ⟨α, ?_, ?_⟩
    · change UniqueGames.DKKMS.bitAt ((bits.drop (i * s)).take s) α.val = true
      exact (gameRowSlice_finBit bits (⟨i, hi⟩ : Fin n) α).trans hα
    · intro β hβ
      apply huniq
      rw [← gameRowSlice_finBit]
      exact hβ
  · rintro ⟨hlen, hrows⟩
    refine ⟨hlen, ?_⟩
    intro a
    have hrow := (gameRowOneLanguage_iff _).mp (hrows a.val a.isLt)
    have hrowlen := gameRowSlice_length bits n s a.val hlen a.isLt
    rw [hrowlen] at hrow
    obtain ⟨α, hα, huniq⟩ := hrow
    refine ⟨α, ?_, ?_⟩
    · change UniqueGames.DKKMS.bitAt bits (finProdFinEquiv (a, α)) = true
      rw [← gameRowSlice_finBit]
      exact hα
    · intro β hβ
      apply huniq
      rw [gameRowSlice_finBit]
      exact hβ

/-- Scan one row named by a unary index alongside a table and its dimensions. -/
noncomputable def gameOneHotRowQuery : Set (List Bool) :=
  {v | gameRowSlice
      (wirePair (wirePairPrefix (wirePairPrefix v)) (wirePairSuffix v)) ∈ gameRowOneLanguage}

/-- A dense table has the declared shape and exactly one true bit per row. -/
noncomputable def gameOneHotTableLanguage : Set (List Bool) :=
  {z | (wirePairPrefix (wirePairPrefix z)).length =
      (wirePairSuffix z).length * (wirePairSuffix (wirePairPrefix z)).length} ∩
  {z | ∀ i < (wirePairSuffix z).length,
    wirePair z (List.replicate i true) ∈ gameOneHotRowQuery}

/-- On a literal triple `((bits, width), rows)`, membership in `gameOneHotTableLanguage` is
`OneHotRows |rows| |width| bits`. -/
theorem gameOneHotTableLanguage_pair_iff (bits width rows : List Bool) :
    wirePair (wirePair bits width) rows ∈ gameOneHotTableLanguage ↔
      OneHotRows rows.length width.length bits := by
  simp only [gameOneHotTableLanguage, Set.mem_inter_iff, Set.mem_ofPred_eq,
    wirePairPrefix_wirePair, wirePairSuffix_wirePair, gameOneHotRowQuery, gameRowSlice_pair,
    List.length_replicate]
  rw [oneHotRows_iff_rowScan]

open UniqueGames.DKKMS in
/-- Check the table dimensions and count the true bits in each declared row. -/
def gameOneHotTableCheck (z : List Bool) : Bool :=
  let fields := wirePairPrefix z
  let rows := (wirePairSuffix z).length
  decide ((wirePairPrefix fields).length = rows * (wirePairSuffix fields).length) &&
    (List.range rows).all fun i =>
      decide ((gameRowSlice (wirePair fields (List.replicate i true))).count true = 1)

open UniqueGames.DKKMS in
theorem gameOneHotTableCheck_eq_true (z : List Bool) :
    gameOneHotTableCheck z = true ↔ z ∈ gameOneHotTableLanguage := by
  simp only [gameOneHotTableCheck, Bool.and_eq_true, List.all_eq_true,
    List.mem_range, decide_eq_true_eq]
  simp only [← gameRowOneLanguage_iff_count,
    gameOneHotTableLanguage, Set.mem_inter_iff,
    Set.mem_ofPred_eq, gameOneHotRowQuery, wirePairPrefix_wirePair, wirePairSuffix_wirePair]

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime UniqueGames.DKKMS in
theorem gameOneHotTableCheck_computableInPolyTime :
    ComputableInPolyTime gameOneHotTableCheck encBits encBool := by
  have hfields := wirePairPrefix_computableInPolyTime
  have hrows := length_bits.comp wirePairSuffix_computableInPolyTime
  have hwidth := length_bits.comp (wirePairSuffix_computableInPolyTime.comp hfields)
  have hbits := length_bits.comp (wirePairPrefix_computableInPolyTime.comp hfields)
  have hshape := decide_eq' hbits (unary_mul' hrows hwidth)
  have harg := wirePair_computableInPolyTime.comp
    ((hfields.comp (fst encBits encUnary)).prod ((bitsReplicate true).comp (snd encBits encUnary)))
  have hrow := gameRowOneCheck_computableInPolyTime.comp (gameRowSlice_computableInPolyTime.comp harg)
  have hall := allWithInput (unary_range' hrows)
    (test := fun z i => decide
      ((gameRowSlice (wirePair (wirePairPrefix z) (List.replicate i true))).count true = 1)) hrow
  exact bool_and.comp (hshape.prod hall)

end
end PCP.Dinur
