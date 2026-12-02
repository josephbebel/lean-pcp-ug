import UniqueGames.KMS.SourceCheck.Thinness.Stream

/-!
# KMS: pairwise-thinness check over the stream of row pairs

For one ordered pair of distinct rows, the composed lookup, rewind and pair-scanner run of
`UniqueGames.KMS.SourceCheck.Thinness.Cursor` decides whether the two rows share at most one
variable coordinate. This file runs that test along the list `rawSourceThinIndexPairs m` of all
ordered pairs, carrying the list of remaining pairs and a Boolean accumulator, and halting when
the list is empty. `rawSourceThinPairStreamRun_initial_eq_physical` shows that the halted value is
`rawSourceThinPhysical? bits`.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open PCP.BGHSV05
open ExecutableSourceEncoding

noncomputable section

/-- The machine-level thinness test for one ordered pair of rows: `true` for a diagonal pair, and
otherwise whether the lookup, rewind and pair-scanner run on the copy of the first row and the
materialized row tape ends in the accepting state. -/
def rawSourceThinPairPhysical?
    {n m : ℕ} (bits : ExecutableSourceEncoding.SourceBitString n m)
    (pair : Fin m × Fin m) : Bool :=
  if pair.1.val == pair.2.val then true
  else decide (
    let lookup := universalTableRun rawSourceRowLookupUniversalTable
      (3 * ((m - 1 - pair.2.val) * (n + 2)) + 1)
      (rawSourceRowLookupUniversalConfig
        (universalLoadTape
          (universalUnaryNat (m - 1 - pair.1.val) ++
            rawSourceRowBinaryWord
              (rawSourceRowWord bits pair.1 ++ [RawSourceRowCell.endMarker]) ++
            universalUnaryNat (m - 1 - pair.2.val)))
        (rawSourceRowBinaryTape
          (rawSourceRowBinaryWord
            (rawSourceRowsMaterializeFromList n m (List.ofFn bits))))
        ((universalUnaryNat (m - 1 - pair.1.val) ++
            rawSourceRowBinaryWord
              (rawSourceRowWord bits pair.1 ++ [RawSourceRowCell.endMarker])).length)
        0 .check)
    let rewind := universalTableRun rawSourceThinLeftRewindUniversalTable
      ((m - 1 - pair.2.val) + 3 * (n + 2))
      (rawSourceThinLeftRewindUniversalConfig
        lookup.leftTape lookup.rightTape lookup.leftHead lookup.rightHead)
    (universalTableRun rawSourcePairBinaryUniversalTable (3 * (n + 2))
      (rawSourcePairBinaryUniversalConfig
        rewind.leftTape rewind.rightTape rewind.leftHead rewind.rightHead (.first .zero))).state =
      rawSourcePairBinaryUniversalTable.acceptState)

/-- States of the pair-stream loop: running with the remaining pairs and the accumulated validity
bit, or halted with the final bit. -/
inductive RawSourceThinPairStreamState
    {n m : ℕ} (bits : ExecutableSourceEncoding.SourceBitString n m) where
  | running : List (Fin m × Fin m) → Bool →
      RawSourceThinPairStreamState bits
  | halted : Bool → RawSourceThinPairStreamState bits

/-- One step of the pair-stream loop: test the next pair and conjoin the result into the
accumulator, or halt when no pairs remain. -/
def rawSourceThinPairStreamStep
    {n m : ℕ} (bits : ExecutableSourceEncoding.SourceBitString n m) :
    RawSourceThinPairStreamState bits → RawSourceThinPairStreamState bits
  | .running [] valid => .halted valid
  | .running (pair :: remaining) valid =>
      .running remaining (valid && rawSourceThinPairPhysical? bits pair)
  | .halted valid => .halted valid

/-- The pair-stream loop iterated `steps` times. -/
def rawSourceThinPairStreamRun
    {n m : ℕ} (bits : ExecutableSourceEncoding.SourceBitString n m) :
    ℕ → RawSourceThinPairStreamState bits → RawSourceThinPairStreamState bits
  | 0, state => state
  | steps + 1, state =>
      rawSourceThinPairStreamRun bits steps
        (rawSourceThinPairStreamStep bits state)

theorem rawSourceThinPairStreamRun_length_succ_running
    {n m : ℕ} (bits : ExecutableSourceEncoding.SourceBitString n m)
    (pairs : List (Fin m × Fin m)) (valid : Bool) :
    rawSourceThinPairStreamRun bits (pairs.length + 1)
        (.running pairs valid) =
      .halted (valid && pairs.all (rawSourceThinPairPhysical? bits)) := by
  induction pairs generalizing valid with
  | nil => simp [rawSourceThinPairStreamRun, rawSourceThinPairStreamStep]
  | cons pair pairs ih =>
      rw [show (pair :: pairs).length + 1 = (pairs.length + 1) + 1 by simp]
      rw [rawSourceThinPairStreamRun]
      rw [rawSourceThinPairStreamStep]
      rw [ih]
      simp [List.all, Bool.and_assoc]

/-- Started on all index pairs with accumulator `true`, the pair-stream loop halts after one step
per pair plus one, with value `rawSourceThinPhysical? bits`. -/
theorem rawSourceThinPairStreamRun_initial_eq_physical
    {n m : ℕ} (bits : ExecutableSourceEncoding.SourceBitString n m) :
    rawSourceThinPairStreamRun bits
        ((rawSourceThinIndexPairs m).length + 1)
        (.running (rawSourceThinIndexPairs m) true) =
      .halted (rawSourceThinPhysical? bits) := by
  rw [rawSourceThinPairStreamRun_length_succ_running]
  simp only [rawSourceThinPhysical?]
  congr 2

end
end ComputationalEncoding
end UniqueGames.KMS
