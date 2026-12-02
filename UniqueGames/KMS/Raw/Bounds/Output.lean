import Boolean.Cube.Functions
import UniqueGames.KMS.Raw.Transport.PaperDecode
import UniqueGames.KMS.Raw.SourceRuntime
import UniqueGames.KMS.Raw.EncodedInput

/-!
# UniqueGames.KMS: direct raw-output wire envelope

The direct raw-coordinate output path is the proof-free scan route used before any semantic
transport to the canonical target representation.  This leaf records its source-valid output
length bound: candidate/cube enumeration is bounded before deduplication, and fixed-width raw
serialization is then absorbed by the direct relation-table work majorant.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open ExecutableSourceEncoding
open PCP.BGHSV05
open UniqueGames.KMS.ExecutableCandidateEnumeration

noncomputable section

/-- The direct candidate/cube scan has no more words than its explicit scan-work envelope. -/
theorem rawCandidatePairWordsFromDirectScan_length_le_work
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m) :
    (rawCandidatePairWordsFromDirectScan? (ell := ell) (k := k) T).length ≤
      rawCandidatePairScanWork (ell := ell) (k := k) T := by
  classical
  let candidates : List (RawCandidateCode m k) :=
    rawCandidateCodes (ell := ell) (k := k) T
  let cubes : List (Boolean.BooleanCube (2 ^ ell)) := rawCubeCodesDirect ell
  have hflat_le :
      ∀ {α β : Type} (xs : List α) (f : α → List β) (bound : ℕ),
        (∀ x, (f x).length ≤ bound) →
          (xs.flatMap f).length ≤ xs.length * bound := by
    intro α β xs f bound hf
    induction xs with
    | nil => simp
    | cons x xs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        calc
          (f x).length + (xs.flatMap f).length ≤
              bound + xs.length * bound := Nat.add_le_add (hf x) ih
          _ = (xs.length + 1) * bound := by ring
  have hcube : ∀ leftCandidate rightCandidate : RawCandidateCode m k,
      (cubes.flatMap (fun leftCube =>
        cubes.filterMap (fun rightCube =>
          rawCandidatePairWordFromDirectScan? T leftCandidate rightCandidate leftCube rightCube))).length ≤
        cubes.length * cubes.length := by
    intro leftCandidate rightCandidate
    refine hflat_le
      (xs := cubes)
      (f := fun leftCube => cubes.filterMap (fun rightCube =>
        rawCandidatePairWordFromDirectScan? T leftCandidate rightCandidate leftCube rightCube))
      (bound := cubes.length) ?_
    intro leftCube
    exact List.length_filterMap_le _ _
  have hmiddle : ∀ leftCandidate : RawCandidateCode m k,
      (candidates.flatMap (fun rightCandidate =>
        cubes.flatMap (fun leftCube =>
          cubes.filterMap (fun rightCube =>
            rawCandidatePairWordFromDirectScan? T leftCandidate rightCandidate leftCube rightCube)))).length ≤
        candidates.length * (cubes.length * cubes.length) := by
    intro leftCandidate
    refine hflat_le
      (xs := candidates)
      (f := fun rightCandidate =>
        cubes.flatMap (fun leftCube =>
          cubes.filterMap (fun rightCube =>
            rawCandidatePairWordFromDirectScan? T leftCandidate rightCandidate leftCube rightCube)))
      (bound := cubes.length * cubes.length) ?_
    intro rightCandidate
    exact hcube leftCandidate rightCandidate
  have houter :
      (candidates.flatMap (fun leftCandidate =>
        candidates.flatMap (fun rightCandidate =>
          cubes.flatMap (fun leftCube =>
            cubes.filterMap (fun rightCube =>
              rawCandidatePairWordFromDirectScan? T leftCandidate rightCandidate leftCube rightCube))))).length ≤
        candidates.length * (candidates.length * (cubes.length * cubes.length)) := by
    refine hflat_le
      (xs := candidates)
      (f := fun leftCandidate =>
        candidates.flatMap (fun rightCandidate =>
          cubes.flatMap (fun leftCube =>
            cubes.filterMap (fun rightCube =>
              rawCandidatePairWordFromDirectScan? T leftCandidate rightCandidate leftCube rightCube))))
      (bound := candidates.length * (cubes.length * cubes.length)) ?_
    intro leftCandidate
    exact hmiddle leftCandidate
  have hbound :
    (candidates.flatMap (fun leftCandidate =>
      candidates.flatMap (fun rightCandidate =>
        cubes.flatMap (fun leftCube =>
          cubes.filterMap (fun rightCube =>
            rawCandidatePairWordFromDirectScan? T leftCandidate rightCandidate leftCube rightCube))))).length ≤
      candidates.length ^ 2 * cubes.length ^ 2
  · calc
      _ ≤ candidates.length * (candidates.length * (cubes.length * cubes.length)) := houter
      _ = candidates.length ^ 2 * cubes.length ^ 2 := by ring
  have hcubeLen : (rawCubeCodesDirect ell).length = (rawCubeCodes ell).length := by
    rw [rawCubeCodesDirect_eq_rawCubeCodes]
  simpa [rawCandidatePairWordsFromDirectScan?, candidates, cubes,
    rawCandidatePairScanWork, hcubeLen] using hbound

/-- A source passing the three physical checks emits at most the direct relation-table work
majorant times the explicit fixed raw-word width. -/
theorem rawEncodedKMSRawOutputDirect_sourceValid_length_le_work_width
    {n m ell k : ℕ} (hell : 1 ≤ ell)
    (bits : SourceBitString n m)
    (hcard : rawSourceRowsCardMachineValid? bits = true)
    (hthin : rawSourceThinPhysical? bits = true)
    (hdegree : rawSourceDegreePhysical? bits = true) :
    (rawEncodedKMSRawOutputDirect (ell := ell) (k := k) hell
      (rawSourceThinInputWord bits)).length ≤
      rawDirectRelationTableMachineWorkAt ell k m *
        (2 * ((m + 2 ^ (3 * k)) + 2 ^ ell)) := by
  rw [rawEncodedKMSRawOutputDirect_eq_rawEncodedKMSRawOutput]
  rw [rawEncodedKMSRawOutput_rawSourceThinInputWord_of_valid]
  simp only [List.length_ofFn]
  let hcardSemantic : ExecutableSourceEncoding.Raw.sourceCardValid? bits = true :=
    (rawSourceRowsCardMachineValid?_iff bits).1 hcard
  let hthinSemantic : ExecutableSourceEncoding.Raw.sourcePairwiseThin? bits = true := by
    rw [← rawSourceThinIndexPairs_all_accept_physical_iff bits]
    exact hthin
  let hdegreeSemantic : ExecutableSourceEncoding.Raw.sourceDegreeFive? bits = true :=
    (rawSourceDegreePhysical?_iff bits).1 hdegree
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
  let words := rawCandidatePairWordsFromRawScan?
    (ell := ell) (k := k) T
  have hwords : rawEncodedKMSRawRelationWords (ell := ell) (k := k) hell bits = words := by
    simp [rawEncodedKMSRawRelationWords, hcard, hthinSemantic, hdegreeSemantic, words, T]
  rw [hwords]
  have hdirectEq := rawCandidatePairWordsFromDirectScan?_eq_of_card
    (ell := ell) (k := k) T
  have hscan : words.length ≤ rawCandidatePairScanWork (ell := ell) (k := k) T := by
    dsimp [words]
    rw [← hdirectEq]
    exact rawCandidatePairWordsFromDirectScan_length_le_work T
  have hdedup : words.dedup.length ≤ words.length := words.dedup_sublist.length_le
  have hscanAt := rawCandidatePairScanWork_le_at (ell := ell) (k := k) T
  have hpre : words.dedup.length *
      (2 * ((m + 2 ^ (3 * k)) + 2 ^ ell)) ≤
      rawCandidatePairWireWorkAt ell k m := by
    calc
      words.dedup.length * (2 * ((m + 2 ^ (3 * k)) + 2 ^ ell)) ≤
          words.length * (2 * ((m + 2 ^ (3 * k)) + 2 ^ ell)) :=
        Nat.mul_le_mul_right _ hdedup
      _ ≤ rawCandidatePairScanWork (ell := ell) (k := k) T *
          (2 * ((m + 2 ^ (3 * k)) + 2 ^ ell)) :=
        Nat.mul_le_mul_right _ hscan
      _ ≤ ((m ^ k * 2 ^ (2 ^ (3 * k))) ^ 2 *
          (2 ^ (2 ^ ell)) ^ 2) *
          (2 * ((m + 2 ^ (3 * k)) + 2 ^ ell)) :=
        Nat.mul_le_mul_right
          (2 * ((m + 2 ^ (3 * k)) + 2 ^ ell)) hscanAt
      _ = rawCandidatePairWireWorkAt ell k m := by
        simp [rawCandidatePairWireWorkAt,
          localCharacteristicBLCOrderedPairBitWidthAt]
  have hslot : rawCandidatePairWireWorkAt ell k m ≤
      rawCandidatePairSlotMachineWorkAt ell k m := by
    unfold rawCandidatePairSlotMachineWorkAt
    omega
  have hvalidated : rawCandidatePairSlotMachineWorkAt ell k m ≤
      rawValidatedRelationTableMachineWorkAt ell k m := by
    unfold rawValidatedRelationTableMachineWorkAt
    omega
  have hwork : rawCandidatePairWireWorkAt ell k m ≤
      rawDirectRelationTableMachineWorkAt ell k m := by
    exact hslot.trans (hvalidated.trans (by
      unfold rawDirectRelationTableMachineWorkAt
      omega))
  have hwidth : 1 ≤ 2 * ((m + 2 ^ (3 * k)) + 2 ^ ell) := by
    have hpos : 0 < 2 * ((m + 2 ^ (3 * k)) + 2 ^ ell) := by positivity
    omega
  have hscaled : rawDirectRelationTableMachineWorkAt ell k m ≤
      rawDirectRelationTableMachineWorkAt ell k m *
        (2 * ((m + 2 ^ (3 * k)) + 2 ^ ell)) := by
    calc
      rawDirectRelationTableMachineWorkAt ell k m =
          rawDirectRelationTableMachineWorkAt ell k m * 1 := by simp
      _ ≤ rawDirectRelationTableMachineWorkAt ell k m *
          (2 * ((m + 2 ^ (3 * k)) + 2 ^ ell)) :=
        Nat.mul_le_mul_left _ hwidth
  exact (hpre.trans hwork).trans hscaled

theorem rawEncodedKMSRawOutputDirect_length_le_work_width_of_decoded
    {ell k : ℕ} (hell : 1 ≤ ell) (input : List Bool)
    {n m : ℕ} {source : List Bool}
    (hdecode : rawSourceThinDecodeInput input = some (n, m, source))
    (hlength : source.length = m * (n + 1)) :
    (rawEncodedKMSRawOutputDirect (ell := ell) (k := k) hell input).length ≤
      rawDirectRelationTableMachineWorkAt ell k m *
        (2 * ((m + 2 ^ (3 * k)) + 2 ^ ell)) := by
  let bits := rawSourceBitsOfList n m source
  have hinput : input = rawSourceThinInputWord bits := by
    rw [rawSourceThinDecodeInput_eq_some_iff.mp hdecode]
    simp only [rawSourceThinInputWord, universalEncodeWord]
    rw [rawSourceBitsOfList_toList source hlength]
  rw [hinput]
  by_cases hcard : rawSourceRowsCardMachineValid? bits = true
  · by_cases hthin : rawSourceThinPhysical? bits = true
    · by_cases hdegree : rawSourceDegreePhysical? bits = true
      · exact rawEncodedKMSRawOutputDirect_sourceValid_length_le_work_width
          (k := k) hell bits hcard hthin hdegree
      · rw [rawEncodedKMSRawOutputDirect_eq_rawEncodedKMSRawOutput]
        have hempty := rawEncodedKMSRawOutput_rawSourceThinInputWord_eq_empty_of_invalid
          (k := k) hell bits (Or.inr (Or.inr hdegree))
        rw [hempty]
        exact Nat.zero_le _
    · rw [rawEncodedKMSRawOutputDirect_eq_rawEncodedKMSRawOutput]
      have hempty := rawEncodedKMSRawOutput_rawSourceThinInputWord_eq_empty_of_invalid
        (k := k) hell bits (Or.inr (Or.inl hthin))
      rw [hempty]
      exact Nat.zero_le _
  · rw [rawEncodedKMSRawOutputDirect_eq_rawEncodedKMSRawOutput]
    have hempty := rawEncodedKMSRawOutput_rawSourceThinInputWord_eq_empty_of_invalid
      (k := k) hell bits (Or.inl hcard)
    rw [hempty]
    exact Nat.zero_le _

def rawDirectRelationTableMachineWorkSuccCoefficient (ell k : ℕ) : ℕ :=
  rawDirectRelationTableMachineWorkAt ell k 0 +
    rawDirectRelationTableMachineWorkAt ell k 1 +
    rawDirectRelationTableMachineWorkPolyBoundAt ell k

theorem rawDirectRelationTableMachineWorkAt_le_succ_poly
    {ell k m : ℕ} :
    rawDirectRelationTableMachineWorkAt ell k m ≤
      rawDirectRelationTableMachineWorkSuccCoefficient ell k *
        (m + 1) ^ (4 * k + 5) := by
  let C := rawDirectRelationTableMachineWorkSuccCoefficient ell k
  by_cases hm0 : m = 0
  · subst m
    simp only [Nat.zero_add, Nat.one_pow, Nat.mul_one]
    dsimp [C, rawDirectRelationTableMachineWorkSuccCoefficient]
    omega
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    by_cases hm2 : 2 ≤ m
    · have hwork := rawDirectRelationTableMachineWorkAt_le_polyBound
        (ell := ell) (k := k) hm2
      have hcoeff : rawDirectRelationTableMachineWorkPolyBoundAt ell k ≤ C := by
        dsimp [C, rawDirectRelationTableMachineWorkSuccCoefficient]
        omega
      have hpow : m ^ (4 * k + 5) ≤ (m + 1) ^ (4 * k + 5) := by
        exact Nat.pow_le_pow_left (Nat.le_succ m) _
      calc
        rawDirectRelationTableMachineWorkAt ell k m ≤
            rawDirectRelationTableMachineWorkPolyBoundAt ell k * m ^ (4 * k + 5) := hwork
        _ ≤ C * m ^ (4 * k + 5) :=
          Nat.mul_le_mul_right _ hcoeff
        _ ≤ C * (m + 1) ^ (4 * k + 5) :=
          Nat.mul_le_mul_left _ hpow
    · have hm1eq : m = 1 := by omega
      subst m
      have hcoeff : rawDirectRelationTableMachineWorkAt ell k 1 ≤ C := by
        dsimp [C, rawDirectRelationTableMachineWorkSuccCoefficient]
        omega
      have hpow : 1 ≤ (1 + 1) ^ (4 * k + 5) := by
        exact one_le_pow₀ (by omega)
      calc
        rawDirectRelationTableMachineWorkAt ell k 1 ≤ C := hcoeff
        _ = C * 1 := by simp
        _ ≤ C * (1 + 1) ^ (4 * k + 5) :=
          Nat.mul_le_mul_left _ hpow

def rawEncodedKMSRawOutputTotalPolynomialCoefficient (ell k : ℕ) : ℕ :=
  rawDirectRelationTableMachineWorkSuccCoefficient ell k *
    (2 * (1 + 2 ^ (3 * k) + 2 ^ ell))

theorem rawEncodedKMSRawOutputDirect_total_length_le_polynomial
    {ell k : ℕ} (hell : 1 ≤ ell) (input : List Bool) :
    (rawEncodedKMSRawOutputDirect (ell := ell) (k := k) hell input).length ≤
      rawEncodedKMSRawOutputTotalPolynomialCoefficient ell k *
        (input.length + 1) ^ (4 * k + 6) := by
  cases hdecode : rawSourceThinDecodeInput input with
  | none =>
      simp [rawEncodedKMSRawOutputDirect, hdecode]
  | some value =>
      obtain ⟨n, m, source⟩ := value
      by_cases hlength : source.length = m * (n + 1)
      · have hwork := rawEncodedKMSRawOutputDirect_length_le_work_width_of_decoded
          (k := k) hell input hdecode hlength
        have hmInput : m ≤ input.length := by
          rw [rawSourceThinDecodeInput_success_length hdecode]
          omega
        have hmSucc : m + 1 ≤ input.length + 1 := Nat.add_le_add_right hmInput 1
        have hworkPoly := rawDirectRelationTableMachineWorkAt_le_succ_poly
          (ell := ell) (k := k) (m := m)
        let r : ℕ := 2 ^ (3 * k)
        let s : ℕ := 2 ^ ell
        let B : ℕ := 2 * (1 + r + s)
        have hbase : m + r + s ≤ (1 + r + s) * (m + 1) := by
          have hr : r ≤ r * (m + 1) := by
            simpa using Nat.mul_le_mul_left r (by omega : 1 ≤ m + 1)
          have hs : s ≤ s * (m + 1) := by
            simpa using Nat.mul_le_mul_left s (by omega : 1 ≤ m + 1)
          calc
            m + r + s ≤ m + 1 + r * (m + 1) + s * (m + 1) := by omega
            _ = (1 + r + s) * (m + 1) := by ring
        have hwidth : 2 * ((m + r) + s) ≤ B * (m + 1) := by
          calc
            2 * ((m + r) + s) = 2 * (m + r + s) := by ring
            _ ≤ 2 * ((1 + r + s) * (m + 1)) := Nat.mul_le_mul_left 2 hbase
            _ = B * (m + 1) := by dsimp [B]; ring
        have hpowInput : (m + 1) ^ (4 * k + 6) ≤
            (input.length + 1) ^ (4 * k + 6) := by
          exact Nat.pow_le_pow_left hmSucc _
        let C := rawDirectRelationTableMachineWorkSuccCoefficient ell k
        have hmain :
            (rawEncodedKMSRawOutputDirect (ell := ell) (k := k) hell input).length ≤
              C * B * (m + 1) ^ (4 * k + 6) := by
          calc
            (rawEncodedKMSRawOutputDirect (ell := ell) (k := k) hell input).length ≤
                rawDirectRelationTableMachineWorkAt ell k m *
                  (2 * ((m + 2 ^ (3 * k)) + 2 ^ ell)) := hwork
            _ ≤ (C * (m + 1) ^ (4 * k + 5)) *
                  (2 * ((m + 2 ^ (3 * k)) + 2 ^ ell)) := by
              exact Nat.mul_le_mul_right _ hworkPoly
            _ ≤ (C * (m + 1) ^ (4 * k + 5)) * (B * (m + 1)) := by
              exact Nat.mul_le_mul_left _ (by simpa [r, s, B] using hwidth)
            _ = C * B * (m + 1) ^ (4 * k + 6) := by
              rw [pow_succ]
              ring
        calc
          (rawEncodedKMSRawOutputDirect (ell := ell) (k := k) hell input).length ≤
              C * B * (m + 1) ^ (4 * k + 6) := hmain
          _ ≤ C * B * (input.length + 1) ^ (4 * k + 6) := by
            exact Nat.mul_le_mul_left _ hpowInput
          _ = rawEncodedKMSRawOutputTotalPolynomialCoefficient ell k *
                (input.length + 1) ^ (4 * k + 6) := by
            dsimp [rawEncodedKMSRawOutputTotalPolynomialCoefficient, C, B, r, s]
      · simp [rawEncodedKMSRawOutputDirect, hdecode, hlength]

end
end ComputationalEncoding
end UniqueGames.KMS
