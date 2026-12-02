import ForMathlib.Complexity.DelimitedBitStream
import UniqueGames.KMS.SourceCheck.Thinness.Stream
import CslibFrontier.Foundations.Data.List.Counting

/-!
# The tagged binary pair stream

An off-diagonal record alternates bits of the two terminated row words.
The stream writes each payload bit as `0b` and closes each record with
`10`. A diagonal pair has an empty payload. These are the record
boundaries used by the archived pair traversal.
-/

namespace UniqueGames.KMS.ComputationalEncoding

open ExecutableSourceEncoding (SourceBitString)
open ExecutableSourceEncoding.Raw

noncomputable section

/-- Alternate bits up to the end of the shorter input. -/
def rawSourcePairInterleave (left right : List Bool) : List Bool :=
  (left.zip right).flatMap (fun p => [p.1, p.2])

inductive RawSourcePairInterleavedState where
  | left (parser : RawSourcePairBinaryState)
  | right (parser : RawSourcePairBinaryState) (bit : Bool)
  | terminal (accepted : Bool)
  deriving DecidableEq, Fintype

def rawSourcePairInterleavedState (parser : RawSourcePairBinaryState) : RawSourcePairInterleavedState :=
  match parser with
  | .accept => .terminal true
  | .reject => .terminal false
  | state => .left state

def rawSourcePairInterleavedStep : RawSourcePairInterleavedState → Bool → RawSourcePairInterleavedState
  | .left parser, bit => .right parser bit
  | .right parser leftBit, bit => rawSourcePairInterleavedState (rawSourcePairBinaryNext parser leftBit bit)
  | .terminal accepted, _ => .terminal accepted

theorem rawSourcePairInterleavedStep_pair (parser : RawSourcePairBinaryState) (left right : Bool) :
    rawSourcePairInterleavedStep
        (rawSourcePairInterleavedStep (rawSourcePairInterleavedState parser) left) right =
      rawSourcePairInterleavedState (rawSourcePairBinaryNext parser left right) := by
  cases parser <;> rfl

theorem rawSourcePairBinaryRunState_cons_shift
    (leftBit rightBit : Bool) (left right : List Bool)
    (steps i j : ℕ) (state : RawSourcePairBinaryState) :
    rawSourcePairBinaryRunState (leftBit :: left) (rightBit :: right) steps (i + 1) (j + 1) state =
      rawSourcePairBinaryRunState left right steps i j state := by
  induction steps generalizing i j state with
  | zero => rfl
  | succ steps ih =>
      simp only [rawSourcePairBinaryRunState, rawSourceRowBinaryTape_cons_succ]
      exact ih (i + 1) (j + 1) _

theorem rawSourcePairInterleavedRun_interleave
    (left right : List Bool) (hlength : left.length = right.length)
    (parser : RawSourcePairBinaryState) :
    (rawSourcePairInterleave left right).foldl rawSourcePairInterleavedStep
        (rawSourcePairInterleavedState parser) =
      rawSourcePairInterleavedState (rawSourcePairBinaryRunState left right left.length 0 0 parser) := by
  induction left generalizing right parser with
  | nil =>
      cases right with
      | nil => rfl
      | cons b rest => simp at hlength
  | cons a left ih =>
      cases right with
      | nil => simp at hlength
      | cons b right =>
          change (a :: b :: rawSourcePairInterleave left right).foldl _ _ = _
          simp only [List.foldl_cons, rawSourcePairInterleavedStep_pair, List.length_cons,
            Nat.add_comm left.length 1]
          rw [rawSourcePairBinaryRunState_add (a := 1) (b := left.length)]
          simp only [rawSourcePairBinaryRunState, Nat.zero_add, rawSourcePairBinaryRunState_cons_shift]
          exact ih right (by simpa using hlength) (rawSourcePairBinaryNext parser a b)

/-- The bit-level verdict from an interleaved pair parser. -/
def RawSourcePairInterleavedState.accepted : RawSourcePairInterleavedState → Bool
  | .terminal b => b
  | _ => false

/-- A tape row with its end marker, in the representation used by the pair parser. -/
def rawSourceThinTerminatedRow {n m : ℕ} (bits : SourceBitString n m) (e : Fin m) : List Bool :=
  rawSourceRowBinaryWord (rawSourceRowWord bits e ++ [.endMarker])

@[simp] theorem rawSourceThinTerminatedRow_length {n m : ℕ}
    (bits : SourceBitString n m) (e : Fin m) :
    (rawSourceThinTerminatedRow bits e).length = 3 * (n + 2) := by
  rw [rawSourceThinTerminatedRow, rawSourceRowBinaryWord_length]
  simp [rawSourceRowWord, rawFinList_length]

theorem rawSourcePairInterleaved_terminatedRows_accepted {n m : ℕ}
    (bits : SourceBitString n m) (e f : Fin m) :
    ((rawSourcePairInterleave (rawSourceThinTerminatedRow bits e) (rawSourceThinTerminatedRow bits f)).foldl
      rawSourcePairInterleavedStep (.left (.first .zero))).accepted =
      decide (sourceRowsShareCount bits e f ≤ 1) := by
  change ((rawSourcePairInterleave _ _).foldl rawSourcePairInterleavedStep
    (rawSourcePairInterleavedState (.first .zero))).accepted = _
  rw [rawSourcePairInterleavedRun_interleave _ _ (by simp), rawSourceThinTerminatedRow_length]
  have h := rawSourcePairBinaryRunState_sourceRows_accept_iff bits e f
  change rawSourcePairBinaryRunState (rawSourceThinTerminatedRow bits e)
    (rawSourceThinTerminatedRow bits f) (3 * (n + 2)) 0 0 (.first .zero) = .accept ↔ _ at h
  generalize rawSourcePairBinaryRunState (rawSourceThinTerminatedRow bits e)
    (rawSourceThinTerminatedRow bits f) (3 * (n + 2)) 0 0 (.first .zero) = state at *
  cases state <;> simp_all [rawSourcePairInterleavedState, RawSourcePairInterleavedState.accepted]

/-- Put a zero tag before every payload bit and append the separator `10`. -/
def rawSourceThinEncodeRecord (payload : List Bool) : List Bool :=
  ForMathlib.DelimitedBitStream.encodeRecord payload

def rawSourceThinPairPayload {n m : ℕ} (bits : SourceBitString n m) (pair : Fin m × Fin m) :
    List Bool :=
  if pair.1.val == pair.2.val then [] else
    rawSourcePairInterleave (rawSourceThinTerminatedRow bits pair.1) (rawSourceThinTerminatedRow bits pair.2)

/-- Emit the existing traversal order, including the first diagonal record when
there is at least one row. -/
def rawSourceThinPairStreamInput {n m : ℕ} (bits : SourceBitString n m) : List Bool :=
  (rawSourceThinIndexPairs m).flatMap fun pair => rawSourceThinEncodeRecord (rawSourceThinPairPayload bits pair)

theorem rawSourceThinIndexPairs_count_diagonal (m : ℕ) :
    ((rawSourceThinIndexPairs m).countP fun p => p.1.val == p.2.val) = m := by
  cases m with
  | zero => rfl
  | succ m =>
      have hinner (e : Fin m) :
          ((finList (m + 1)).countP fun f => e.val == f.val) = 1 := by
        have hpred : (fun f : Fin (m + 1) => e.val == f.val) = (· == Fin.castSucc e) := by
          funext f
          apply Bool.eq_iff_iff.mpr
          rw [beq_iff_eq, beq_iff_eq]
          exact ⟨fun h => Fin.ext h.symm, fun h => congrArg Fin.val h.symm⟩
        rw [hpred, ← List.count_eq_countP]
        exact List.count_eq_one_of_mem (finList_nodup (m + 1))
          (finList_mem (m + 1) (Fin.castSucc e))
      have hsum :
          ((finList m).map fun e => (finList (m + 1)).countP fun f => e.val == f.val).sum = m := by
        simp [hinner, rawFinList_length]
      have htail (e : Fin m) : (m == e.val) = false :=
        beq_eq_false_iff_ne.mpr (Nat.ne_of_gt e.isLt)
      simp [rawSourceThinIndexPairs, List.countP_flatMap, Function.comp_def, hsum, htail]

theorem rawSourceThinEncodeRecord_length (payload : List Bool) :
    (rawSourceThinEncodeRecord payload).length = 2 * payload.length + 2 :=
  ForMathlib.DelimitedBitStream.encodeRecord_length payload

/-- Each diagonal uses just its two-bit separator. All other records
carry two terminated row words. -/
theorem rawSourceThinPairStreamInput_length {n m : ℕ} (bits : SourceBitString n m) :
    (rawSourceThinPairStreamInput bits).length =
      2 * (m * m) + 12 * (n + 2) * (m * m - m) := by
  have hrecord (p : Fin m × Fin m) :
      (rawSourceThinEncodeRecord (rawSourceThinPairPayload bits p)).length =
        2 + if p.1.val == p.2.val then 0 else 12 * (n + 2) := by
    rw [rawSourceThinEncodeRecord_length, rawSourceThinPairPayload]
    split
    · rfl
    · unfold rawSourcePairInterleave
      rw [List.length_flatMap_of_forall_length_eq
        (f := fun p : Bool × Bool => [p.1, p.2]) (k := 2) (fun _ _ => rfl)]
      simp only [List.length_zip, rawSourceThinTerminatedRow_length, min_self]
      ring
  have hsum (pairs : List (Fin m × Fin m)) :
      (pairs.flatMap (fun p => rawSourceThinEncodeRecord (rawSourceThinPairPayload bits p))).length =
        2 * pairs.length + 12 * (n + 2) *
          (pairs.length - (pairs.countP fun p => p.1.val == p.2.val)) := by
    induction pairs with
    | nil => simp
    | cons p ps ih =>
        have hle : (ps.countP fun p => p.1.val == p.2.val) ≤ ps.length := List.countP_le_length
        simp only [List.flatMap_cons, List.length_append, hrecord, ih, List.length_cons, List.countP_cons]
        split
        · simp only [Nat.add_zero, Nat.succ_sub_succ_eq_sub]
          omega
        · have hsub : ps.length + 1 - (ps.countP fun p => p.1.val == p.2.val) =
              (ps.length - (ps.countP fun p => p.1.val == p.2.val)) + 1 := by omega
          simp only [Nat.add_zero, hsub, Nat.mul_add, Nat.mul_one]
          omega
  rw [rawSourceThinPairStreamInput, hsum, rawSourceThinIndexPairs_length,
    rawSourceThinIndexPairs_count_diagonal]

end

end UniqueGames.KMS.ComputationalEncoding
