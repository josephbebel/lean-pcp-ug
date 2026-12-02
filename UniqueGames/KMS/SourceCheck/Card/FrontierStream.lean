import ForMathlib.Complexity.DelimitedBitStream
import UniqueGames.KMS.SourceCheck.FrontierMaterialization

/-!
# Row-cardinality checks on the binary source tape

The existing tagged-cell scanner folds over the exact binary output of
the Frontier row writer. Its finite control yields a linear-time,
constant-workspace check on that tape.
-/

namespace UniqueGames.KMS.ComputationalEncoding

open ExecutableSourceEncoding (SourceBitString)
open ExecutableSourceEncoding.Raw PCP.BGHSV05 Turing.MultiTapeTM

theorem rawSourceRowBinaryRunState_cons_shift
    (bit : Bool) (word : List Bool) (steps head : ℕ) (state : RawSourceRowBinaryState) :
    rawSourceRowBinaryRunState (bit :: word) steps (head + 1) state =
      rawSourceRowBinaryRunState word steps head state := by
  induction steps generalizing head state with
  | zero => rfl
  | succ steps ih =>
      simp only [rawSourceRowBinaryRunState, rawSourceRowBinaryMove, TapeConfig.move,
        rawSourceRowBinaryTape_cons_succ]
      exact ih (head + 1) _

theorem rawSourceRowBinaryFold_eq_runState (word : List Bool) (state : RawSourceRowBinaryState) :
    word.foldl rawSourceRowBinaryNext state =
      rawSourceRowBinaryRunState word word.length 0 state := by
  induction word generalizing state with
  | nil => rfl
  | cons bit word ih =>
      rw [List.foldl_cons, List.length_cons, Nat.add_comm word.length 1,
        rawSourceRowBinaryRunState_add (a := 1) (b := word.length)]
      simp only [rawSourceRowBinaryRunState, Nat.zero_add, rawSourceRowBinaryRunState_cons_shift]
      exact ih _

def rawSourceCardStreamVerdict (word : List Bool) : Bool :=
  decide (word.foldl rawSourceRowBinaryNext (.first .start) = .first .accept)

theorem rawSourceCardStreamVerdict_computableInO :
    ComputableInO rawSourceCardStreamVerdict encBits encBool List.length (fun _ => 0) :=
  ForMathlib.DelimitedBitStream.finiteFoldVerdict_computableInO rawSourceRowBinaryNext
    (.first .start) (fun state => decide (state = .first .accept))

theorem rawSourceCardStreamVerdict_source {n m : ℕ} (bits : SourceBitString n m) :
    rawSourceCardStreamVerdict (rawSourceRowBinaryWord (rawSourceRowsTapeWord bits)) =
      sourceCardValid? bits := by
  rw [rawSourceCardStreamVerdict, rawSourceRowBinaryFold_eq_runState, rawSourceRowBinaryWord_length,
    rawSourceRowBinaryRunState_word]
  exact Bool.eq_iff_iff.mpr (by simpa using rawSourceRowsFold_tapeWord_iff bits)

/-- Defaulted list indexing gives the same tagged rows as the typed view
of the payload, regardless of the length of the original bit list. -/
theorem rawSourceRowsMaterializeFromList_eq_bitsOfList (n m : ℕ) (source : List Bool) :
    rawSourceRowsMaterializeFromList n m source =
      rawSourceRowsTapeWord (rawSourceBitsOfList n m source) := by
  have hrow (e : Fin m) :
      rawSourceRowWordFromList n m source e = rawSourceRowWord (rawSourceBitsOfList n m source) e := rfl
  have hcont (rows : List (Fin m)) :
      rawSourceRowsContinuationFromList n m source rows =
        rawSourceRowsContinuation (rawSourceBitsOfList n m source) rows := by
    induction rows with
    | nil => rfl
    | cons e rows ih =>
        simp only [rawSourceRowsContinuationFromList, rawSourceRowsContinuation, hrow, ih]
  unfold rawSourceRowsMaterializeFromList rawSourceRowsTapeWord
  cases finList m with
  | nil => rfl
  | cons e rows =>
      simp only [rawSourceRowsTapeWordFromList, rawSourceRowsTapeWordFromRows, hrow, hcont]

theorem frontierSourceRowsWord_verdict_card (p : SourcePayload) :
    rawSourceCardStreamVerdict (frontierSourceRowsWord p) = frontierSourceCardValid p := by
  obtain ⟨n, m, source⟩ := p
  rw [frontierSourceRowsWord_eq, rawSourceRowsMaterializeFromList_eq_bitsOfList,
    rawSourceCardStreamVerdict_source, frontierSourceCardValid_eq]

end UniqueGames.KMS.ComputationalEncoding
