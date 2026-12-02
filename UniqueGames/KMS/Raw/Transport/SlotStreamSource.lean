import UniqueGames.KMS.Raw.Transport.SlotStream
import UniqueGames.KMS.Raw.Transport.RuntimeCarrier

/-!
# UniqueGames.KMS: source-derived raw slot-stream endpoint

This leaf specializes the physical slot-stream segment to the complete candidate carrier derived
from a source table.  It keeps the concatenated Boolean wire as the tape and uses the existing
source-valid raw scan theorem only at the final aggregate `filterMap` endpoint.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open ExecutableSourceEncoding
open UniqueGames.KMS.ExecutableCandidateEnumeration
open PCP.BGHSV05

noncomputable section

theorem rawRelationSlotStreamRuntimeMachine_run_source_slots
    {n m ell k : ℕ}
    (source : Fin (m * (n + 1)) → Bool)
    (hell : 1 ≤ ell)
    (hcardMachine : rawSourceRowsCardMachineValid? source = true)
    (hthinPhysical : rawSourceThinPhysical? source = true)
    (hdegreePhysical : rawSourceDegreePhysical? source = true) :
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
    let slots := rawCandidatePairScanSlots
      (n := n) (m := m) (ell := ell) (k := k) T
    TapeConfig.run (rawRelationSlotStreamRuntimeMachine hell)
        (rawRelationSlotStreamRuntimeSegmentSteps hell source slots)
        { tape := fun i => (rawRelationSlotStreamRuntimeInput source slots).getD i false,
          head := 0,
          state := RawRelationSlotStreamRuntimeState.load
            (N := slots.length) (n := n) (m := m) (ell := ell) (k := k)
            ⟨0, by simp⟩ ⟨0, by omega⟩ (fun _ => false) ∅ } =
      { tape := fun i => (rawRelationSlotStreamRuntimeInput source slots).getD i false,
        head := rawRelationSlotWireLength n m ell k * slots.length,
        state := RawRelationSlotStreamRuntimeState.halted
          (N := slots.length) (n := n) (m := m) (ell := ell) (k := k)
          (rawCandidatePairWordsFromRawScan? (k := k) (ell := ell) T).toFinset } := by
  dsimp only
  let T := ExecutableSourceEncoding.Raw.sourceTableDecode source
  let slots := rawCandidatePairScanSlots
    (n := n) (m := m) (ell := ell) (k := k) T
  have hsegment := rawRelationSlotStreamRuntimeMachine_run_segment
    (N := slots.length) (n := n) (m := m) (ell := ell) (k := k)
    hell source ⟨0, by simp⟩ slots (by simp)
    (emitted := ∅) (head := 0)
    (tape := fun i => (rawRelationSlotStreamRuntimeInput source slots).getD i false)
    (htape := by simp)
  rw [hsegment]
  simp only [Finset.empty_union]
  have hsource := rawRuntimeSlotWords_filterMap_eq_rawScan
    (n := n) (m := m) (ell := ell) (k := k) source hell
    hcardMachine hthinPhysical hdegreePhysical
  have hbuffers :
      (rawRelationSlotWireBuffers source slots).filterMap
          (rawRelationSlotRuntimeRawWord?) =
        slots.filterMap (fun slot =>
          rawRelationSlotRuntimeRawWord? (n := n) (m := m) (ell := ell) (k := k)
            (rawRelationSlotWireDecode
              (n := n) (m := m) (ell := ell) (k := k)
              (fun i => (rawRelationSlotWireInput
                (n := n) (m := m) (ell := ell) (k := k) source slot).getD i.val false))) := by
    simp [rawRelationSlotWireBuffers, List.filterMap_map]
  rw [hbuffers, hsource]
  simp [T, slots]

end
end ComputationalEncoding
end UniqueGames.KMS
