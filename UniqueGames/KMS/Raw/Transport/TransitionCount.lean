import UniqueGames.KMS.Raw.Physical.UniversalInput

/-!
# UniqueGames.KMS: uniform transition-count bound for the physical source/output runtime

The fixed-control runtime has one branch-sensitive transition count.  This leaf exposes its
paper-facing aggregate phase majorant, retaining the source row wire, ordered-pair carrier,
variable carrier, slot carrier, and fixed-width output length through the bound.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open ExecutableSourceEncoding
open UniqueGames.KMS.ExecutableCandidateEnumeration

noncomputable section

theorem rawPhysicalSourceRelationTableOutputTransitionCount_le_expanded_phase_count
    {n m ell k : ℕ} (hell : 1 ≤ ell)
    (source : SourceBitString n m) :
    rawPhysicalSourceRelationTableOutputTransitionCount (ell := ell) (k := k) source ≤
      (rawSourceRowsTapeWord source).length + 1 +
        (1 + ((rawSourceThinIndexPairs m).length + 1 +
          (1 + ((Raw.finList n).length + 1 +
            (1 + (((rawCandidatePairScanSlots
              (n := n) (m := m) (ell := ell) (k := k)
              (Raw.sourceTableDecode source)).length + 1 +
              (1 + ((rawCanonicalSourceRelationTableOutputTable
                (ell := ell) (k := k) source).toList.length *
                localCharacteristicBLCOrderedPairBitWidthAt ell k m + 1))) + 1)))))) := by
  classical
  by_cases hcard : rawSourceRowsCardMachineValid? source = true
  · by_cases hthin : rawSourceThinPhysical? source = true
    · by_cases hdegree : rawSourceDegreePhysical? source = true
      · simp [rawPhysicalSourceRelationTableOutputTransitionCount,
          rawPhysicalSourceRelationTableOutputCanonicalSteps,
          rawRelationSlotWireBuffers, rawCandidatePairScanSlots,
          hcard, hthin, hdegree]
      · simp [rawPhysicalSourceRelationTableOutputTransitionCount, hcard, hthin, hdegree]
    · simp [rawPhysicalSourceRelationTableOutputTransitionCount, hcard, hthin]
  · simp [rawPhysicalSourceRelationTableOutputTransitionCount, hcard]

end
end ComputationalEncoding
end UniqueGames.KMS
