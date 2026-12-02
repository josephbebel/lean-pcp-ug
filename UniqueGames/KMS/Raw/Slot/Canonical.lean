import UniqueGames.KMS.Raw.Slot.Words
import UniqueGames.KMS.Raw.Slot.Runtime

/-!
# KMS: canonical words of accepted relation slots

For a relation slot (a pair of candidates with a cube for each), the slot runtime of
`UniqueGames.KMS.Raw.Slot.Runtime` computes a word in raw candidate coordinates
(`rawRelationSlotRuntimeRawWord?`), while `rawRelationSlotCanonicalWord?` computes the word in the
canonical vertex encoding. This file defines `rawRelationSlotRuntimeCanonicalWord?`, which uses the
raw runtime as an accept/reject test and returns the canonical word only when the raw runtime
produces a word.

The main result, `rawRelationSlotRuntimeCanonicalWord?_wireInput_eq_canonical`, shows that on a
source passing the three source checks this agrees with `rawRelationSlotCanonicalWord?`. The
canonical word encodes the cubes relabeled by the color equivalences of the two candidates, so the
raw and canonical words differ; what agrees is whether a word is produced
(`rawCandidatePairWordFromRawScan_some_iff_canonical`).
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open ExecutableSourceEncoding
open KMS.ExecutableCandidateEnumeration
open PCP.BGHSV05
open TransitiveColoring
open TransitiveFamily

noncomputable section

/-- For two valid candidates over a source table satisfying the three source conditions, the raw
scan produces the conflict word of the slot exactly when the canonical scan produces a word. When
the scan yields constraint maps for the pair, both happen exactly when the two cubes are not
compatible under them; otherwise neither happens. -/
theorem rawCandidatePairWordFromRawScan_some_iff_canonical
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell)
    (leftCandidate rightCandidate : RawCandidateCode m k)
    (leftCube rightCube : Boolean.BooleanCube (2 ^ ell))
    (hleftHeader : rawLegitimateHeader? T k leftCandidate.1 = true)
    (hleftValid : rawLocalBlockSpanValid? (ell := ell) T leftCandidate.1 leftCandidate.2 = true)
    (hrightHeader : rawLegitimateHeader? T k rightCandidate.1 = true)
    (hrightValid : rawLocalBlockSpanValid? (ell := ell) T rightCandidate.1 rightCandidate.2 = true) :
    rawCandidatePairWordFromRawScan? (ell := ell) T
        leftCandidate rightCandidate leftCube rightCube =
        some (rawCandidatePairCodeEncode leftCandidate rightCandidate leftCube rightCube) ↔
      rawCandidatePairWordFromRawScanCanonical? (ell := ell) T hcard hthin hdegree
        leftCandidate rightCandidate leftCube rightCube ≠ none := by
  let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
  let x := rawCandidateVertexOfValid T hcard hthin hdegree
    leftCandidate.1 leftCandidate.2 hleftHeader hleftValid
  let y := rawCandidateVertexOfValid T hcard hthin hdegree
    rightCandidate.1 rightCandidate.2 hrightHeader hrightValid
  let sourceEquiv := rawCandidateColorEquivOfValid T hcard hthin hdegree
    leftCandidate.1 leftCandidate.2 hleftHeader hleftValid
  let targetEquiv := rawCandidateColorEquivOfValid T hcard hthin hdegree
    rightCandidate.1 rightCandidate.2 hrightHeader hrightValid
  by_cases heval : rawCandidateConstraintMapsFromScan? (ell := ell) T
      leftCandidate rightCandidate = none
  · simp [rawCandidatePairWordFromRawScan?, rawCandidatePairWordFromRawScanCanonical?,
      hleftHeader, hleftValid, hrightHeader, hrightValid,
      rawCandidatePairWordFromRawScanCanonicalOfValid, heval]
  · obtain ⟨raw, hrawEval⟩ : ∃ raw,
        rawCandidateConstraintMapsFromScan? (ell := ell) T
          leftCandidate rightCandidate = some raw := by
      cases h : rawCandidateConstraintMapsFromScan? (ell := ell) T
          leftCandidate rightCandidate with
      | none => exact (heval h).elim
      | some raw => exact ⟨raw, rfl⟩
    have htransport := rawCandidateConstraintMapsFromScan?_semanticTransport_of_valid
      T hcard hthin hdegree hell leftCandidate rightCandidate
      hleftHeader hleftValid hrightHeader hrightValid raw hrawEval
    dsimp at htransport
    rcases htransport with ⟨c, quotient, hgame, hraw⟩
    have hcloud := rawCloudCompatible_relabel_of_rawCubes
      sourceEquiv.symm targetEquiv.symm quotient c raw hraw leftCube rightCube
    have hcloud' : rawCloudCompatible? raw leftCube rightCube = true ↔
        TransitiveFamily.cloudCompatible c
          (permuteCube sourceEquiv leftCube) (permuteCube targetEquiv rightCube) := by
      simpa using hcloud
    have hrawWord :
        rawCandidatePairWordFromRawScan? (ell := ell) T
            leftCandidate rightCandidate leftCube rightCube =
          some (rawCandidatePairCodeEncode leftCandidate rightCandidate leftCube rightCube) ↔
          ¬ rawCloudCompatible? raw leftCube rightCube = true := by
      simp [rawCandidatePairWordFromRawScan?, hrawEval]
    have hcanonicalWord :
        rawCandidatePairWordFromRawScanCanonical? (ell := ell) T hcard hthin hdegree
            leftCandidate rightCandidate leftCube rightCube ≠ none ↔
          ¬ rawCloudCompatible? raw leftCube rightCube = true := by
      simp [rawCandidatePairWordFromRawScanCanonical?, hleftHeader, hleftValid,
        hrightHeader, hrightValid, rawCandidatePairWordFromRawScanCanonicalOfValid,
        hrawEval]
    constructor
    · intro h
      apply hcanonicalWord.mpr
      intro hcompatible
      exact (hrawWord.mp h) hcompatible
    · intro h
      apply hrawWord.mpr
      exact hcanonicalWord.mp h

/-- The canonical word of a slot, gated by the raw slot runtime: `none` when
`rawRelationSlotRuntimeRawWord?` rejects the slot, and `rawRelationSlotCanonicalWord?` otherwise. -/
noncomputable def rawRelationSlotRuntimeCanonicalWord?
    {n m ell k : ℕ}
    (buffer : RawRelationSlotWireBuffer n m ell k) :
    Option (Fin (localCharacteristicBLCOrderedPairBitWidthAt ell k m) → Bool) :=
  match rawRelationSlotRuntimeRawWord? buffer with
  | none => none
  | some _ => rawRelationSlotCanonicalWord? buffer

/-- On a source passing the card, thinness and degree checks, the gated canonical word of the slot
buffer decoded from the wire input agrees with `rawRelationSlotCanonicalWord?`. -/
theorem rawRelationSlotRuntimeCanonicalWord?_wireInput_eq_canonical
    {n m ell k : ℕ}
    (source : Fin (m * (n + 1)) → Bool)
    (slot : RawCandidatePairScanSlot m ell k)
    (hell : 1 ≤ ell)
    (hcardMachine : rawSourceRowsCardMachineValid? source = true)
    (hthinPhysical : rawSourceThinPhysical? source = true)
    (hdegreePhysical : rawSourceDegreePhysical? source = true) :
    rawRelationSlotRuntimeCanonicalWord? (n := n) (m := m) (ell := ell) (k := k)
        (rawRelationSlotWireDecode (n := n) (m := m) (ell := ell) (k := k)
          (fun i => (rawRelationSlotWireInput source slot).getD i.val false)) =
      rawRelationSlotCanonicalWord? (n := n) (m := m) (ell := ell) (k := k)
        (rawRelationSlotWireDecode (n := n) (m := m) (ell := ell) (k := k)
          (fun i => (rawRelationSlotWireInput source slot).getD i.val false)) := by
  let hcardSemantic : ExecutableSourceEncoding.Raw.sourceCardValid? source = true :=
    (rawSourceRowsCardMachineValid?_iff source).1 hcardMachine
  let hthinSemantic : ExecutableSourceEncoding.Raw.sourcePairwiseThin? source = true := by
    rw [← rawSourceThinIndexPairs_all_accept_physical_iff source]
    exact hthinPhysical
  let hdegreeSemantic : ExecutableSourceEncoding.Raw.sourceDegreeFive? source = true :=
    (rawSourceDegreePhysical?_iff source).1 hdegreePhysical
  let T := ExecutableSourceEncoding.Raw.sourceTableDecode source
  let hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3 :=
    ExecutableSourceEncoding.Raw.sourceCardValid_condition source hcardSemantic
  let hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1 :=
    ExecutableSourceEncoding.Raw.sourcePairwiseThin_condition source hthinSemantic
  let hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5 :=
    ExecutableSourceEncoding.Raw.sourceDegreeFive_condition source hdegreeSemantic
  have hraw := rawRelationSlotRuntimeRawWord?_eq_rawScan_of_valid_source
    (n := n) (m := m) (ell := ell) (k := k)
    source slot hcardMachine hthinPhysical hdegreePhysical
  have hcanonical := rawRelationSlotCanonicalWord?_decode_input
    (n := n) (m := m) (ell := ell) (k := k)
    source slot hcardMachine hthinPhysical hdegreePhysical
  dsimp only at hraw hcanonical
  let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
  have hIm : I.m = m := by
    rfl
  have hraw' :
      rawRelationSlotRuntimeRawWord? (n := n) (m := m) (ell := ell) (k := k)
          (rawRelationSlotWireDecode
            (n := n) (m := m) (ell := ell) (k := k)
            (fun i => (rawRelationSlotWireInput source slot).getD i.val false)) =
        rawCandidatePairWordFromRawScan? (ell := ell) T
          slot.leftCandidate slot.rightCandidate slot.leftCube slot.rightCube := by
    simpa [T, hcard, hthin, hdegree] using hraw
  have hcanonical' :
      rawRelationSlotCanonicalWord? (n := n) (m := m) (ell := ell) (k := k)
          (rawRelationSlotWireDecode
            (n := n) (m := m) (ell := ell) (k := k)
            (fun i => (rawRelationSlotWireInput source slot).getD i.val false)) =
        Option.map (rawCanonicalWordAt I hIm)
          (rawCandidatePairWordFromRawScanCanonical? (ell := ell) T hcard hthin hdegree
            slot.leftCandidate slot.rightCandidate slot.leftCube slot.rightCube) := by
    simpa [I, T, hcard, hthin, hdegree] using hcanonical
  simp only [rawRelationSlotRuntimeCanonicalWord?]
  rw [hraw', hcanonical']
  by_cases hleftHeader : rawLegitimateHeader? T k slot.leftCandidate.1 = true
  · by_cases hleftValid : rawLocalBlockSpanValid? (ell := ell) T
        slot.leftCandidate.1 slot.leftCandidate.2 = true
    · by_cases hrightHeader : rawLegitimateHeader? T k slot.rightCandidate.1 = true
      · by_cases hrightValid : rawLocalBlockSpanValid? (ell := ell) T
            slot.rightCandidate.1 slot.rightCandidate.2 = true
        · have htransport := rawCandidatePairWordFromRawScan_some_iff_canonical
            T hcard hthin hdegree hell slot.leftCandidate slot.rightCandidate
            slot.leftCube slot.rightCube hleftHeader hleftValid hrightHeader hrightValid
          have hrawNone :
              rawCandidatePairWordFromRawScan? (ell := ell) T
                  slot.leftCandidate slot.rightCandidate slot.leftCube slot.rightCube = none ↔
                rawCandidatePairWordFromRawScanCanonical? (ell := ell) T hcard hthin hdegree
                  slot.leftCandidate slot.rightCandidate slot.leftCube slot.rightCube = none := by
            constructor
            · intro hnone
              by_contra hcanonical
              have hsome := htransport.mpr hcanonical
              rw [hnone] at hsome
              cases hsome
            · intro hnone
              by_contra hraw
              cases hword : rawCandidatePairWordFromRawScan? (ell := ell) T
                  slot.leftCandidate slot.rightCandidate slot.leftCube slot.rightCube with
              | none => exact hraw hword
              | some rawWord =>
                have hrawCode :
                      rawCandidatePairWordFromRawScan? (ell := ell) T
                          slot.leftCandidate slot.rightCandidate slot.leftCube slot.rightCube =
                        some (rawCandidatePairCodeEncode slot.leftCandidate slot.rightCandidate
                          slot.leftCube slot.rightCube) := by
                    have hrawWordCode : rawWord =
                        rawCandidatePairCodeEncode slot.leftCandidate slot.rightCandidate
                          slot.leftCube slot.rightCube := by
                      unfold rawCandidatePairWordFromRawScan? at hword
                      split at hword
                      · cases hword
                      · split at hword
                        · cases hword
                        · exact (Option.some.inj hword).symm
                    rw [hword, hrawWordCode]
                have hcanonicalSome := htransport.mp hrawCode
                rw [hnone] at hcanonicalSome
                exact hcanonicalSome rfl
          cases hrawWord : rawCandidatePairWordFromRawScan? (ell := ell) T
              slot.leftCandidate slot.rightCandidate slot.leftCube slot.rightCube with
          | none =>
              have hcanonicalNone := hrawNone.mp hrawWord
              simp [hcanonicalNone]
          | some rawWord =>
              have hcanonicalSome :
                  rawCandidatePairWordFromRawScanCanonical? (ell := ell) T hcard hthin hdegree
                    slot.leftCandidate slot.rightCandidate slot.leftCube slot.rightCube ≠ none := by
                intro hnone
                have hrawNone' := hrawNone.mpr hnone
                simp [hrawNone'] at hrawWord
              simp
        · simp [rawCandidatePairWordFromRawScan?, rawCandidateConstraintMapsFromScan?,
            rawCandidatePairWordFromRawScanCanonical?, hleftHeader, hleftValid,
            hrightHeader, hrightValid]
      · simp [rawCandidatePairWordFromRawScan?, rawCandidateConstraintMapsFromScan?,
          rawCandidatePairWordFromRawScanCanonical?, hleftHeader, hleftValid, hrightHeader]
    · simp [rawCandidatePairWordFromRawScan?, rawCandidateConstraintMapsFromScan?,
        rawCandidatePairWordFromRawScanCanonical?, hleftHeader, hleftValid]
  · have hrawNone :
        rawCandidatePairWordFromRawScan? (ell := ell) T
            slot.leftCandidate slot.rightCandidate slot.leftCube slot.rightCube = none := by
      unfold rawCandidatePairWordFromRawScan?
      simp [rawCandidateConstraintMapsFromScan?, hleftHeader]
    have hcanonicalNone :
        rawCandidatePairWordFromRawScanCanonical? (ell := ell) T hcard hthin hdegree
            slot.leftCandidate slot.rightCandidate slot.leftCube slot.rightCube = none := by
      unfold rawCandidatePairWordFromRawScanCanonical?
      simp [hleftHeader]
    simp [hrawNone, hcanonicalNone]

end
end ComputationalEncoding
end UniqueGames.KMS
