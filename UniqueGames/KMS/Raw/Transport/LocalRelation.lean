import Boolean.Cube.Functions
import UniqueGames.KMS.Raw.Slot.Canonical

/-!
# UniqueGames.KMS: the paper-facing raw relation invariant

Section 4 only requires a common color alphabet of the prescribed cardinality.  The raw
candidate enumeration therefore supplies a valid deterministic coordinate system: each valid
candidate carries its own proved color equivalence to the semantic `Fin (2 ^ ell)` alphabet.
This leaf proves that the raw pair stream is exactly the semantic conflict relation after those
candidate-specific relabelings, and records the resulting aggregate table membership theorem.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open ExecutableSourceEncoding
open UniqueGames.KMS.ExecutableCandidateEnumeration
open OuterPoints
open PCP.BGHSV05
open TransitiveColoring
open TransitiveFamily

noncomputable section

set_option maxHeartbeats 30000000 in
theorem rawCandidatePairWordFromRawScan_some_iff_scanConflict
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
      localCharacteristicBLCConflictFromScan?
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).regular.thin
          hell
          (localCharacteristicGlobalBlockVertexEncode
            (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
            (rawCandidateVertexOfValid T hcard hthin hdegree
              leftCandidate.1 leftCandidate.2 hleftHeader hleftValid),
            permuteCube
              (rawCandidateColorEquivOfValid T hcard hthin hdegree
                leftCandidate.1 leftCandidate.2 hleftHeader hleftValid)
              leftCube)
          (localCharacteristicGlobalBlockVertexEncode
            (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
            (rawCandidateVertexOfValid T hcard hthin hdegree
              rightCandidate.1 rightCandidate.2 hrightHeader hrightValid),
            permuteCube
              (rawCandidateColorEquivOfValid T hcard hthin hdegree
                rightCandidate.1 rightCandidate.2 hrightHeader hrightValid)
              rightCube) := by
  let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
  let x := rawCandidateVertexOfValid T hcard hthin hdegree
    leftCandidate.1 leftCandidate.2 hleftHeader hleftValid
  let y := rawCandidateVertexOfValid T hcard hthin hdegree
    rightCandidate.1 rightCandidate.2 hrightHeader hrightValid
  let sourceEquiv := rawCandidateColorEquivOfValid T hcard hthin hdegree
    leftCandidate.1 leftCandidate.2 hleftHeader hleftValid
  let targetEquiv := rawCandidateColorEquivOfValid T hcard hthin hdegree
    rightCandidate.1 rightCandidate.2 hrightHeader hrightValid
  change rawCandidatePairWordFromRawScan? (ell := ell) T
      leftCandidate rightCandidate leftCube rightCube =
      some (rawCandidatePairCodeEncode leftCandidate rightCandidate leftCube rightCube) ↔
    localCharacteristicBLCConflictFromScan? I.regular.thin hell
      (localCharacteristicGlobalBlockVertexEncode I x, permuteCube sourceEquiv leftCube)
      (localCharacteristicGlobalBlockVertexEncode I y, permuteCube targetEquiv rightCube)
  by_cases heval : rawCandidateConstraintMapsFromScan? (ell := ell) T
      leftCandidate rightCandidate = none
  · have hconflict : ¬ localCharacteristicBLCConflictFromScan? I.regular.thin hell
        (localCharacteristicGlobalBlockVertexEncode I x, permuteCube sourceEquiv leftCube)
        (localCharacteristicGlobalBlockVertexEncode I y, permuteCube targetEquiv rightCube) := by
      intro h
      rw [localCharacteristicBLCConflictFromScan?_iff] at h
      obtain ⟨c, hgame, hcloud⟩ :=
        (localCharacteristicBLCConflict?_encode_iff I.regular.thin hell x y
          (permuteCube sourceEquiv leftCube) (permuteCube targetEquiv rightCube)).1 h
      change globalBlockGameConstraint I.regular.thin hell x y = some c at hgame
      have hrawExists := rawCandidateConstraintMapsFromScan?_some_of_valid_of_gameConstraint
        T hcard hthin hdegree hell leftCandidate rightCandidate
        hleftHeader hleftValid hrightHeader hrightValid (by
          refine ⟨c, ?_⟩
          simpa [I, x, y] using hgame)
      obtain ⟨raw, hrawEval⟩ := hrawExists
      have hbad := heval.symm.trans hrawEval
      cases hbad
    constructor
    · intro h
      simp [rawCandidatePairWordFromRawScan?, heval] at h
    · intro h
      exact (hconflict h).elim
  · obtain ⟨raw, hrawEval⟩ : ∃ raw,
        rawCandidateConstraintMapsFromScan? (ell := ell) T
          leftCandidate rightCandidate = some raw := by
      cases h : rawCandidateConstraintMapsFromScan? (ell := ell) T
          leftCandidate rightCandidate with
      | none => exact (heval h).elim
      | some raw => exact ⟨raw, rfl⟩
    obtain ⟨c, quotient, hgame, hraw⟩ :=
      rawCandidateConstraintMapsFromScan?_semanticTransport_of_valid
        T hcard hthin hdegree hell leftCandidate rightCandidate
        hleftHeader hleftValid hrightHeader hrightValid raw hrawEval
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
    have hconflict_iff :
        localCharacteristicBLCConflictFromScan? I.regular.thin hell
          (localCharacteristicGlobalBlockVertexEncode I x, permuteCube sourceEquiv leftCube)
          (localCharacteristicGlobalBlockVertexEncode I y, permuteCube targetEquiv rightCube) ↔
          ¬ rawCloudCompatible? raw leftCube rightCube = true := by
      rw [localCharacteristicBLCConflictFromScan?_iff]
      constructor
      · intro h
        obtain ⟨c0, hgame0, hnotCloud0⟩ :=
          (localCharacteristicBLCConflict?_encode_iff I.regular.thin hell x y
            (permuteCube sourceEquiv leftCube) (permuteCube targetEquiv rightCube)).1 h
        have hc : c0 = c := Option.some.inj (hgame0.symm.trans hgame)
        intro hrawCloud
        apply hnotCloud0
        simpa [hc] using hcloud'.mp hrawCloud
      · intro hnotRawCloud
        apply (localCharacteristicBLCConflict?_encode_iff I.regular.thin hell x y
          (permuteCube sourceEquiv leftCube) (permuteCube targetEquiv rightCube)).2
        refine ⟨c, ?_, ?_⟩
        · change globalBlockGameConstraint I.regular.thin hell x y = some c
          exact hgame
        · intro hcloudSemantic
          apply hnotRawCloud
          exact hcloud'.mpr hcloudSemantic
    exact hrawWord.trans hconflict_iff.symm

theorem mem_rawEncodedLocalCharacteristicBLCRelationTableFromRawScan_iff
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
    (word : Fin (2 * ((m + 2 ^ (3 * k)) + 2 ^ ell)) → Bool) :
    word ∈ rawEncodedLocalCharacteristicBLCRelationTableFromRawScan (ell := ell) T ↔
      ∃ (leftCandidate rightCandidate : RawCandidateCode m k)
        (leftCube rightCube : Boolean.BooleanCube (2 ^ ell)),
        leftCandidate ∈ rawCandidateCodes (ell := ell) (k := k) T ∧
        rightCandidate ∈ rawCandidateCodes (ell := ell) (k := k) T ∧
        ∃ (hleftHeader : rawLegitimateHeader? T k leftCandidate.1 = true)
          (hleftValid : rawLocalBlockSpanValid? (ell := ell) T
            leftCandidate.1 leftCandidate.2 = true)
          (hrightHeader : rawLegitimateHeader? T k rightCandidate.1 = true)
          (hrightValid : rawLocalBlockSpanValid? (ell := ell) T
            rightCandidate.1 rightCandidate.2 = true),
          word = rawCandidatePairCodeEncode leftCandidate rightCandidate leftCube rightCube ∧
          localCharacteristicBLCConflictFromScan?
            (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).regular.thin
            hell
            (localCharacteristicGlobalBlockVertexEncode
              (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
              (rawCandidateVertexOfValid T hcard hthin hdegree
                leftCandidate.1 leftCandidate.2 hleftHeader hleftValid),
              permuteCube
                (rawCandidateColorEquivOfValid T hcard hthin hdegree
                  leftCandidate.1 leftCandidate.2 hleftHeader hleftValid)
                leftCube)
            (localCharacteristicGlobalBlockVertexEncode
              (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
              (rawCandidateVertexOfValid T hcard hthin hdegree
                rightCandidate.1 rightCandidate.2 hrightHeader hrightValid),
              permuteCube
                (rawCandidateColorEquivOfValid T hcard hthin hdegree
                  rightCandidate.1 rightCandidate.2 hrightHeader hrightValid)
                rightCube) := by
  classical
  change word ∈ (rawCandidatePairWordsFromRawScan? (ell := ell) T).toFinset ↔ _
  constructor
  · intro hword
    rw [List.mem_toFinset] at hword
    simp only [rawCandidatePairWordsFromRawScan?, List.mem_flatMap, List.mem_filterMap]
      at hword
    rcases hword with ⟨leftCandidate, hleftCandidate, rightCandidate, hrightCandidate,
      leftCube, _, rightCube, _, hwordEq⟩
    have hleft := (mem_rawCandidateCodes_iff T hcard leftCandidate).1 hleftCandidate
    have hright := (mem_rawCandidateCodes_iff T hcard rightCandidate).1 hrightCandidate
    rcases hleft with ⟨hleftHeader, hleftValid⟩
    rcases hright with ⟨hrightHeader, hrightValid⟩
    have hslotCode :
        rawCandidatePairWordFromRawScan? (ell := ell) T
            leftCandidate rightCandidate leftCube rightCube =
          some (rawCandidatePairCodeEncode leftCandidate rightCandidate leftCube rightCube) := by
      cases heval : rawCandidateConstraintMapsFromScan? (ell := ell) T
          leftCandidate rightCandidate with
      | none =>
          simp [rawCandidatePairWordFromRawScan?, heval] at hwordEq
      | some raw =>
          by_cases hcompatible : rawCloudCompatible? raw leftCube rightCube = true
          · simp [rawCandidatePairWordFromRawScan?, heval, hcompatible] at hwordEq
          · simp [rawCandidatePairWordFromRawScan?, heval, hcompatible]
    have hconflict :=
      (rawCandidatePairWordFromRawScan_some_iff_scanConflict
        T hcard hthin hdegree hell leftCandidate rightCandidate leftCube rightCube
        hleftHeader hleftValid hrightHeader hrightValid).1 hslotCode
    refine ⟨leftCandidate, rightCandidate, leftCube, rightCube,
      hleftCandidate, hrightCandidate, hleftHeader, hleftValid,
      hrightHeader, hrightValid, ?_, hconflict⟩
    exact Option.some.inj (hwordEq.symm.trans hslotCode)
  · rintro ⟨leftCandidate, rightCandidate, leftCube, rightCube,
      hleftCandidate, hrightCandidate, hleftHeader, hleftValid,
      hrightHeader, hrightValid, hwordEq, hconflict⟩
    have hslotCode :=
      (rawCandidatePairWordFromRawScan_some_iff_scanConflict
        T hcard hthin hdegree hell leftCandidate rightCandidate leftCube rightCube
        hleftHeader hleftValid hrightHeader hrightValid).2 hconflict
    have hslotWord :
        rawCandidatePairWordFromRawScan? (ell := ell) T
            leftCandidate rightCandidate leftCube rightCube = some word := by
      simpa [hwordEq] using hslotCode
    apply List.mem_toFinset.mpr
    simp only [rawCandidatePairWordsFromRawScan?, List.mem_flatMap, List.mem_filterMap]
    refine ⟨leftCandidate, hleftCandidate, rightCandidate, hrightCandidate,
      leftCube, ?_, rightCube, ?_, hslotWord⟩
    · rw [← List.mem_toFinset]
      simpa only [rawCubeCodes_toFinset] using (Finset.mem_univ leftCube)
    · rw [← List.mem_toFinset]
      simpa only [rawCubeCodes_toFinset] using (Finset.mem_univ rightCube)

end
end ComputationalEncoding
end UniqueGames.KMS
