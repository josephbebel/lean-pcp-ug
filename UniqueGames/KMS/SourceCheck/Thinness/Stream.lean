import UniqueGames.KMS.SourceCheck.Thinness.Cursor

/-!
# Khot–Minzer–Safra (KMS): the thinness check over a flat list of pairs

The thinness promise on the source instance asks that any two distinct equations share at most one
variable. The encoded check enumerates the ordered pairs of equations as one flat list
`rawSourceThinIndexPairs m` and runs a two-tape scanner on each off-diagonal pair. This file proves
that the resulting Boolean `all` equals the nested pairwise predicate
`ExecutableSourceEncoding.Raw.sourcePairwiseThin?`, first with the scanner run on freshly copied
rows (`rawSourceThinIndexPairs_all_accept_iff`) and then for `rawSourceThinPhysical?`, where each
pair is evaluated by row lookup, a rewind and the pair scan
(`rawSourceThinIndexPairs_all_accept_physical_iff`). Diagonal pairs are accepted without a scan.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open PCP.BGHSV05
open ExecutableSourceEncoding

noncomputable section

/-- `sourcePairwiseThin?` holds if and only if every ordered pair of equations passes the diagonal
guard or shares at most one variable. -/
theorem rawSourcePairwiseThin_all_eq_true_iff
    {n m : ℕ} (bits : Fin (m * (n + 1)) → Bool) :
    ExecutableSourceEncoding.Raw.sourcePairwiseThin? bits = true ↔
      ∀ e e' : Fin m,
        (if e.val == e'.val then true
        else Nat.ble
          (ExecutableSourceEncoding.Raw.sourceRowsShareCount bits e e') 1) = true := by
  unfold ExecutableSourceEncoding.Raw.sourcePairwiseThin?
  constructor
  · intro h e e'
    have houter := (List.all_eq_true.mp h) e
      (ExecutableSourceEncoding.Raw.finList_mem m e)
    exact (List.all_eq_true.mp houter) e'
      (ExecutableSourceEncoding.Raw.finList_mem m e')
  · intro h
    apply List.all_eq_true.mpr
    intro e he
    apply List.all_eq_true.mpr
    intro e' he'
    exact h e e'

/-- Running the pair scanner on freshly copied rows over the flat pair list computes
`sourcePairwiseThin?`. -/
theorem rawSourceThinIndexPairs_all_accept_iff
    {n m : ℕ} (bits : ExecutableSourceEncoding.SourceBitString n m) :
    (rawSourceThinIndexPairs m).all (fun p =>
      if p.1.val == p.2.val then true
      else decide ((universalTableRun rawSourcePairBinaryUniversalTable
        (3 * (n + 2))
        (rawSourcePairBinaryUniversalConfig
          (rawSourceRowBinaryTape
            (universalUnaryNat 0 ++ rawSourceRowBinaryWord
              (rawSourceRowWord bits p.1 ++ [RawSourceRowCell.endMarker])))
          (rawSourceRowBinaryTape
            (universalUnaryNat 0 ++ rawSourceRowBinaryWord
              (rawSourceRowWord bits p.2 ++ [RawSourceRowCell.endMarker])))
          1 1 (.first .zero))).state = rawSourcePairBinaryUniversalTable.acceptState)) =
      ExecutableSourceEncoding.Raw.sourcePairwiseThin? bits := by
  have hpair (e e' : Fin m) :
      (if e.val == e'.val then true
      else decide ((universalTableRun rawSourcePairBinaryUniversalTable
        (3 * (n + 2))
        (rawSourcePairBinaryUniversalConfig
          (rawSourceRowBinaryTape
            (universalUnaryNat 0 ++ rawSourceRowBinaryWord
              (rawSourceRowWord bits e ++ [RawSourceRowCell.endMarker])))
          (rawSourceRowBinaryTape
            (universalUnaryNat 0 ++ rawSourceRowBinaryWord
              (rawSourceRowWord bits e' ++ [RawSourceRowCell.endMarker])))
          1 1 (.first .zero))).state = rawSourcePairBinaryUniversalTable.acceptState)) =
        (if e.val == e'.val then true
        else Nat.ble (ExecutableSourceEncoding.Raw.sourceRowsShareCount bits e e') 1) := by
    by_cases h : e.val == e'.val
    · simp [h]
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      have hiff := rawSourcePairBinaryUniversalRun_twoCopiedRows_accept_iff
        bits ([] : List (Fin m)) [] e e'
      apply Bool.eq_iff_iff.mpr
      constructor
      · intro hdec
        rw [Nat.ble_eq]
        exact hiff.mp (of_decide_eq_true hdec)
      · intro hble
        apply (decide_eq_true_eq).mpr
        apply hiff.mpr
        rw [← Nat.ble_eq]
        exact hble
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    apply (rawSourcePairwiseThin_all_eq_true_iff _).mpr
    intro e e'
    have hvalue := (List.all_eq_true.mp h) (e, e')
      ((rawSourceThinIndexPairs_mem_iff e e').2 ⟨
        ExecutableSourceEncoding.Raw.finList_mem m e,
        ExecutableSourceEncoding.Raw.finList_mem m e'⟩)
    rw [hpair e e'] at hvalue
    exact hvalue
  · intro h
    apply (rawSourceThinIndexPairs_all_eq_true_iff).mpr
    intro e e'
    rw [hpair e e']
    exact (rawSourcePairwiseThin_all_eq_true_iff bits).mp h e e'

/-- The thinness check as the encoded machine evaluates it: for each ordered pair `(e, e')` of
distinct equations in `rawSourceThinIndexPairs m`, look up row `e'` in the materialized row list,
rewind the left tape, and run the pair scanner; the result is `true` when every scan accepts. -/
noncomputable def rawSourceThinPhysical?
    {n m : ℕ} (bits : ExecutableSourceEncoding.SourceBitString n m) : Bool :=
  (rawSourceThinIndexPairs m).all (fun p =>
    if p.1.val == p.2.val then true
    else decide (
      let lookup := universalTableRun rawSourceRowLookupUniversalTable
        (3 * ((m - 1 - p.2.val) * (n + 2)) + 1)
        (rawSourceRowLookupUniversalConfig
          (universalLoadTape
            (universalUnaryNat (m - 1 - p.1.val) ++
              rawSourceRowBinaryWord
                (rawSourceRowWord bits p.1 ++ [RawSourceRowCell.endMarker]) ++
              universalUnaryNat (m - 1 - p.2.val)))
          (rawSourceRowBinaryTape
            (rawSourceRowBinaryWord
              (rawSourceRowsMaterializeFromList n m (List.ofFn bits))))
          ((universalUnaryNat (m - 1 - p.1.val) ++
              rawSourceRowBinaryWord
                (rawSourceRowWord bits p.1 ++ [RawSourceRowCell.endMarker])).length)
          0 .check)
      let rewind := universalTableRun rawSourceThinLeftRewindUniversalTable
        ((m - 1 - p.2.val) + 3 * (n + 2))
        (rawSourceThinLeftRewindUniversalConfig
          lookup.leftTape lookup.rightTape lookup.leftHead lookup.rightHead)
      (universalTableRun rawSourcePairBinaryUniversalTable (3 * (n + 2))
        (rawSourcePairBinaryUniversalConfig
          rewind.leftTape rewind.rightTape rewind.leftHead rewind.rightHead (.first .zero))).state =
        rawSourcePairBinaryUniversalTable.acceptState))

/-- The machine's thinness check `rawSourceThinPhysical?` computes the pairwise thinness predicate
`sourcePairwiseThin?`. -/
theorem rawSourceThinIndexPairs_all_accept_physical_iff
    {n m : ℕ} (bits : ExecutableSourceEncoding.SourceBitString n m) :
    rawSourceThinPhysical? bits =
      ExecutableSourceEncoding.Raw.sourcePairwiseThin? bits := by
  simp only [rawSourceThinPhysical?]
  have hpair (e e' : Fin m) :
      (if e.val == e'.val then true
      else decide (
        let lookup := universalTableRun rawSourceRowLookupUniversalTable
          (3 * ((m - 1 - e'.val) * (n + 2)) + 1)
          (rawSourceRowLookupUniversalConfig
            (universalLoadTape
              (universalUnaryNat (m - 1 - e.val) ++
                rawSourceRowBinaryWord
                  (rawSourceRowWord bits e ++ [RawSourceRowCell.endMarker]) ++
                universalUnaryNat (m - 1 - e'.val)))
            (rawSourceRowBinaryTape
              (rawSourceRowBinaryWord
                (rawSourceRowsMaterializeFromList n m (List.ofFn bits))))
            ((universalUnaryNat (m - 1 - e.val) ++
                rawSourceRowBinaryWord
                  (rawSourceRowWord bits e ++ [RawSourceRowCell.endMarker])).length)
            0 .check)
        let rewind := universalTableRun rawSourceThinLeftRewindUniversalTable
          ((m - 1 - e'.val) + 3 * (n + 2))
          (rawSourceThinLeftRewindUniversalConfig
            lookup.leftTape lookup.rightTape lookup.leftHead lookup.rightHead)
        (universalTableRun rawSourcePairBinaryUniversalTable (3 * (n + 2))
          (rawSourcePairBinaryUniversalConfig
            rewind.leftTape rewind.rightTape rewind.leftHead rewind.rightHead (.first .zero))).state =
          rawSourcePairBinaryUniversalTable.acceptState)) =
        (if e.val == e'.val then true
        else Nat.ble (ExecutableSourceEncoding.Raw.sourceRowsShareCount bits e e') 1) := by
    by_cases h : e.val == e'.val
    · simp [h]
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      have hiff := rawSourceThinPairCursor_materialized_accept_iff bits e e'
      apply Bool.eq_iff_iff.mpr
      constructor
      · intro hdec
        rw [Nat.ble_eq]
        exact hiff.mp (of_decide_eq_true hdec)
      · intro hble
        apply (decide_eq_true_eq).mpr
        apply hiff.mpr
        rw [← Nat.ble_eq]
        exact hble
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    apply (rawSourcePairwiseThin_all_eq_true_iff _).mpr
    intro e e'
    have hvalue := (List.all_eq_true.mp h) (e, e')
      ((rawSourceThinIndexPairs_mem_iff e e').2 ⟨
        ExecutableSourceEncoding.Raw.finList_mem m e,
        ExecutableSourceEncoding.Raw.finList_mem m e'⟩)
    rw [hpair e e'] at hvalue
    exact hvalue
  · intro h
    apply (rawSourceThinIndexPairs_all_eq_true_iff).mpr
    intro e e'
    rw [hpair e e']
    exact (rawSourcePairwiseThin_all_eq_true_iff bits).mp h e e'

end
end ComputationalEncoding
end UniqueGames.KMS
