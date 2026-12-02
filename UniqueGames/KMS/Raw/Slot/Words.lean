import UniqueGames.KMS.Raw.Slot.Evaluator

/-!
# KMS: canonical words of slots

This file maps a decoded slot buffer to the canonical word of its candidate pair,
`rawRelationSlotCanonicalWord?`, in the fixed-width format
`localCharacteristicBLCOrderedPairBitWidthAt ell k m` used for the relation table
(`UniqueGames.KMS.Raw.RelationTableCarrier`). The proofs that the decoded source table is valid
are derived inside the definition from the Boolean source checks, so the result type depends
only on `m`, `ell` and `k`. `rawRelationSlotCanonicalWords?_wireBuffers_eq` shows that decoding
the wires of a list of slots and collecting their words is the `filterMap` of
`rawCandidatePairWordFromRawScanCanonical?` over the slots.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open ExecutableSourceEncoding
open KMS.ExecutableCandidateEnumeration
open PCP.BGHSV05

noncomputable section

/-- Recasts a word of width `localCharacteristicBLCOrderedPairBitWidth I ell k` as a word of width
`localCharacteristicBLCOrderedPairBitWidthAt ell k m`, given `I.m = m`; the bits are unchanged. -/
def rawCanonicalWordAt
    {m ell k : ℕ}
    (I : DKKMS.BundledThreeLin)
    (hI : I.m = m)
    (word : Fin (localCharacteristicBLCOrderedPairBitWidth I ell k) → Bool) :
    Fin (localCharacteristicBLCOrderedPairBitWidthAt ell k m) → Bool :=
  fun i => word (Fin.cast
    ((localCharacteristicBLCOrderedPairBitWidth_eq_at I ell k).trans
      (congrArg (localCharacteristicBLCOrderedPairBitWidthAt ell k) hI)).symm i)

/-- The canonical word of a slot buffer. If the source bits pass the card, thinness and degree
checks, it is the word `rawCandidatePairWordFromRawScanCanonical?` of the buffer's slot over the
decoded source table, recast to the fixed width by `rawCanonicalWordAt`; otherwise `none`. -/
noncomputable def rawRelationSlotCanonicalWord?
    {n m ell k : ℕ}
    (buffer : RawRelationSlotWireBuffer n m ell k) :
    Option (Fin (localCharacteristicBLCOrderedPairBitWidthAt ell k m) → Bool) := by
  classical
  let bits := buffer.sourceBits
  exact if hcardMachine : rawSourceRowsCardMachineValid? bits = true then
    let hcardSemantic : ExecutableSourceEncoding.Raw.sourceCardValid? bits = true :=
      (rawSourceRowsCardMachineValid?_iff bits).1 hcardMachine
    if hthinPhysical : rawSourceThinPhysical? bits = true then
      have hthinSemantic : ExecutableSourceEncoding.Raw.sourcePairwiseThin? bits = true := by
        rw [← rawSourceThinIndexPairs_all_accept_physical_iff bits]
        exact hthinPhysical
      if hdegreePhysical : rawSourceDegreePhysical? bits = true then
        let hdegreeSemantic : ExecutableSourceEncoding.Raw.sourceDegreeFive? bits = true :=
          (rawSourceDegreePhysical?_iff bits).1 hdegreePhysical
        let T := ExecutableSourceEncoding.Raw.sourceTableDecode bits
        let hcard' : ∀ e : Fin m,
            (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3 :=
          ExecutableSourceEncoding.Raw.sourceCardValid_condition bits hcardSemantic
        let hthin' : ∀ e e' : Fin m, e ≠ e' →
            (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
              ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1 :=
          ExecutableSourceEncoding.Raw.sourcePairwiseThin_condition bits hthinSemantic
        let hdegree' : ∀ i : Fin n,
            (Finset.univ.filter
              (fun e : Fin m => i ∈
                ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5 :=
          ExecutableSourceEncoding.Raw.sourceDegreeFive_condition bits hdegreeSemantic
        Option.map
          (rawCanonicalWordAt (m := m)
            (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard' hthin' hdegree') (by rfl))
          (rawCandidatePairWordFromRawScanCanonical? (ell := ell) T hcard' hthin' hdegree'
            buffer.slot.leftCandidate buffer.slot.rightCandidate
            buffer.slot.leftCube buffer.slot.rightCube)
      else none
    else none
  else none

/-- The buffers obtained by writing the slot wire of each slot in `slots` over `source` and
decoding it. -/
def rawRelationSlotWireBuffers
    {n m ell k : ℕ}
    (source : Fin (m * (n + 1)) → Bool)
    (slots : List (RawCandidatePairScanSlot m ell k)) :
    List (RawRelationSlotWireBuffer n m ell k) :=
  slots.map (fun slot =>
    rawRelationSlotWireDecode
      (fun i => (rawRelationSlotWireInput source slot).getD i.val false))

/-- The canonical words of a list of buffers, dropping the buffers that have none. -/
noncomputable def rawRelationSlotCanonicalWords?
    {n m ell k : ℕ}
    (buffers : List (RawRelationSlotWireBuffer n m ell k)) :
    List (Fin (localCharacteristicBLCOrderedPairBitWidthAt ell k m) → Bool) :=
  buffers.filterMap (rawRelationSlotCanonicalWord?)

/-- On a source that passes the card, thinness and degree checks, the canonical word of the
decoded slot wire is `rawCandidatePairWordFromRawScanCanonical?` of the slot, recast to the fixed
width. -/
theorem rawRelationSlotCanonicalWord?_decode_input
    {n m ell k : ℕ}
    (source : Fin (m * (n + 1)) → Bool)
    (slot : RawCandidatePairScanSlot m ell k)
    (hcard : rawSourceRowsCardMachineValid? source = true)
    (hthin : rawSourceThinPhysical? source = true)
    (hdegree : rawSourceDegreePhysical? source = true) :
    let hcardSemantic : ExecutableSourceEncoding.Raw.sourceCardValid? source = true :=
      (rawSourceRowsCardMachineValid?_iff source).1 hcard
    let hthinSemantic : ExecutableSourceEncoding.Raw.sourcePairwiseThin? source = true := by
      rw [← rawSourceThinIndexPairs_all_accept_physical_iff source]
      exact hthin
    let hdegreeSemantic : ExecutableSourceEncoding.Raw.sourceDegreeFive? source = true :=
      (rawSourceDegreePhysical?_iff source).1 hdegree
    let T := ExecutableSourceEncoding.Raw.sourceTableDecode source
    let hcard' : ∀ e : Fin m,
        (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3 :=
      ExecutableSourceEncoding.Raw.sourceCardValid_condition source hcardSemantic
    let hthin' : ∀ e e' : Fin m, e ≠ e' →
        (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1 :=
      ExecutableSourceEncoding.Raw.sourcePairwiseThin_condition source hthinSemantic
    let hdegree' : ∀ i : Fin n,
        (Finset.univ.filter
          (fun e : Fin m => i ∈
            ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5 :=
      ExecutableSourceEncoding.Raw.sourceDegreeFive_condition source hdegreeSemantic
    rawRelationSlotCanonicalWord? (n := n) (m := m) (ell := ell) (k := k)
        (rawRelationSlotWireDecode
          (n := n) (m := m) (ell := ell) (k := k)
          (fun i => (rawRelationSlotWireInput source slot).getD i.val false)) =
      Option.map
        (rawCanonicalWordAt (m := m)
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard' hthin' hdegree') (by rfl))
        (rawCandidatePairWordFromRawScanCanonical? (ell := ell) T hcard' hthin' hdegree'
          slot.leftCandidate slot.rightCandidate slot.leftCube slot.rightCube) := by
  rw [rawRelationSlotWireDecode_input source slot]
  unfold rawRelationSlotCanonicalWord?
  simp only [RawRelationSlotWireBuffer.slot]
  simp [hcard, hthin, hdegree]

/-- On a source that passes the card, thinness and degree checks, the canonical words of the
decoded wires of `slots` are the `filterMap` over `slots` of
`rawCandidatePairWordFromRawScanCanonical?`, recast to the fixed width. -/
theorem rawRelationSlotCanonicalWords?_wireBuffers_eq
    {n m ell k : ℕ}
    (source : Fin (m * (n + 1)) → Bool)
    (slots : List (RawCandidatePairScanSlot m ell k))
    (hcard : rawSourceRowsCardMachineValid? source = true)
    (hthin : rawSourceThinPhysical? source = true)
    (hdegree : rawSourceDegreePhysical? source = true) :
    let hcardSemantic : ExecutableSourceEncoding.Raw.sourceCardValid? source = true :=
      (rawSourceRowsCardMachineValid?_iff source).1 hcard
    let hthinSemantic : ExecutableSourceEncoding.Raw.sourcePairwiseThin? source = true := by
      rw [← rawSourceThinIndexPairs_all_accept_physical_iff source]
      exact hthin
    let hdegreeSemantic : ExecutableSourceEncoding.Raw.sourceDegreeFive? source = true :=
      (rawSourceDegreePhysical?_iff source).1 hdegree
    let T := ExecutableSourceEncoding.Raw.sourceTableDecode source
    let hcard' : ∀ e : Fin m,
        (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3 :=
      ExecutableSourceEncoding.Raw.sourceCardValid_condition source hcardSemantic
    let hthin' : ∀ e e' : Fin m, e ≠ e' →
        (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1 :=
      ExecutableSourceEncoding.Raw.sourcePairwiseThin_condition source hthinSemantic
    let hdegree' : ∀ i : Fin n,
        (Finset.univ.filter
          (fun e : Fin m => i ∈
            ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5 :=
      ExecutableSourceEncoding.Raw.sourceDegreeFive_condition source hdegreeSemantic
    let word : RawCandidatePairScanSlot m ell k →
        Option (Fin (localCharacteristicBLCOrderedPairBitWidthAt ell k m) → Bool) :=
      fun slot => Option.map
        (rawCanonicalWordAt (m := m)
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard' hthin' hdegree') (by rfl))
        (rawCandidatePairWordFromRawScanCanonical? (ell := ell) T hcard' hthin' hdegree' slot.leftCandidate slot.rightCandidate
            slot.leftCube slot.rightCube)
    rawRelationSlotCanonicalWords? (rawRelationSlotWireBuffers source slots) =
      slots.filterMap word := by
  dsimp only
  let hcardSemantic : ExecutableSourceEncoding.Raw.sourceCardValid? source = true :=
    (rawSourceRowsCardMachineValid?_iff source).1 hcard
  let hthinSemantic : ExecutableSourceEncoding.Raw.sourcePairwiseThin? source = true := by
    rw [← rawSourceThinIndexPairs_all_accept_physical_iff source]
    exact hthin
  let hdegreeSemantic : ExecutableSourceEncoding.Raw.sourceDegreeFive? source = true :=
    (rawSourceDegreePhysical?_iff source).1 hdegree
  let T := ExecutableSourceEncoding.Raw.sourceTableDecode source
  let hcard' : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3 :=
    ExecutableSourceEncoding.Raw.sourceCardValid_condition source hcardSemantic
  let hthin' : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1 :=
    ExecutableSourceEncoding.Raw.sourcePairwiseThin_condition source hthinSemantic
  let hdegree' : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5 :=
    ExecutableSourceEncoding.Raw.sourceDegreeFive_condition source hdegreeSemantic
  let word : RawCandidatePairScanSlot m ell k →
      Option (Fin (localCharacteristicBLCOrderedPairBitWidthAt ell k m) → Bool) :=
    fun slot => Option.map
      (rawCanonicalWordAt (m := m)
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard' hthin' hdegree') (by rfl))
      (rawCandidatePairWordFromRawScanCanonical? (ell := ell) T hcard' hthin' hdegree' slot.leftCandidate slot.rightCandidate
          slot.leftCube slot.rightCube)
  induction slots with
  | nil => rfl
  | cons slot slots ih =>
      change
        List.filterMap (rawRelationSlotCanonicalWord?)
            (rawRelationSlotWireDecode
              (fun i => (rawRelationSlotWireInput source slot).getD i.val false) ::
              rawRelationSlotWireBuffers source slots) =
          List.filterMap word (slot :: slots)
      simp only [List.filterMap_cons]
      rw [rawRelationSlotCanonicalWord?_decode_input source slot hcard hthin hdegree]
      have ih' :
          List.filterMap (rawRelationSlotCanonicalWord?)
              (rawRelationSlotWireBuffers source slots) =
            List.filterMap word slots := by
        simpa only [rawRelationSlotCanonicalWords?] using ih
      rw [ih']

end
end UniqueGames.KMS.ComputationalEncoding
