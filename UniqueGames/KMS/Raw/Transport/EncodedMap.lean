import UniqueGames.KMS.Raw.Transport.SourceOutput
import UniqueGames.KMS.Raw.EncodedMap

/-!
# UniqueGames.KMS: total raw-coordinate encoded output map

  The validated raw slot and outer relation-table runtimes produce words in the explicit raw
  coordinate system.  This leaf gives that endpoint the same total self-delimiting input boundary
  as the public canonical map: malformed encodings, wrong source lengths, and failed source-promise
  checks emit the empty wire.  It deliberately stops before canonical semantic relabeling; the
  existing aggregate transport theorem is the paper-facing connection to the public table.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open ExecutableSourceEncoding
open UniqueGames.KMS.ExecutableCandidateEnumeration
open PCP.BGHSV05

/-- The executable raw-coordinate relation-word stream produced by the validated source
evaluator.  The semantic Boolean folds are used at this output boundary; the physical
universal-table predicates are extensionally equal to them by
`rawSourceThinIndexPairs_all_accept_physical_iff` and `rawSourceDegreePhysical?_iff`. -/
def rawEncodedKMSRawRelationWords
    {n m ell k : ℕ} (hell : 1 ≤ ell) (source : SourceBitString n m) :
    List (RawRelationSlotRuntimeWord m ell k) := by
  exact if hcardMachine : rawSourceRowsCardMachineValid? source = true then
    let hcardSemantic : ExecutableSourceEncoding.Raw.sourceCardValid? source = true :=
      (rawSourceRowsCardMachineValid?_iff source).1 hcardMachine
    if hthinSemantic : ExecutableSourceEncoding.Raw.sourcePairwiseThin? source = true then
      if hdegreeSemantic : ExecutableSourceEncoding.Raw.sourceDegreeFive? source = true then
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
        rawCandidatePairWordsFromRawScan? (k := k) (ell := ell) T
      else []
    else []
  else []

/-! The proof-free raw-word producer takes the decoded fixed-size source directly.  Physical promise
    flags are consumed by the surrounding runtime phase; keeping them out of this list evaluator is
    what makes the candidate/cube scan a source-independent Boolean/list computation. -/
def rawEncodedKMSRawRelationWordsDirect
    {n m ell k : ℕ} (hell : 1 ≤ ell) (source : SourceBitString n m) :
    List (RawRelationSlotRuntimeWord m ell k) := by
  exact rawCandidatePairWordsFromDirectScan?
    (ell := ell) (k := k) (ExecutableSourceEncoding.Raw.sourceTableDecode source)

def rawEncodedKMSRawRelationWordBitsDirect
    {n m ell k : ℕ} (hell : 1 ≤ ell) (source : SourceBitString n m) :
    List (List Bool) :=
  (rawEncodedKMSRawRelationWordsDirect (ell := ell) (k := k) hell source).map List.ofFn

theorem rawEncodedKMSRawRelationWordsDirect_eq_of_valid
    {n m ell k : ℕ} (hell : 1 ≤ ell) (source : SourceBitString n m)
    (hcardMachine : rawSourceRowsCardMachineValid? source = true)
    (hthinPhysical : rawSourceThinPhysical? source = true)
    (hdegreePhysical : rawSourceDegreePhysical? source = true) :
    rawEncodedKMSRawRelationWordsDirect (ell := ell) (k := k) hell source =
      rawEncodedKMSRawRelationWords (ell := ell) (k := k) hell source := by
  have hcardSemantic : ExecutableSourceEncoding.Raw.sourceCardValid? source = true :=
    (rawSourceRowsCardMachineValid?_iff source).1 hcardMachine
  have hthinSemantic : ExecutableSourceEncoding.Raw.sourcePairwiseThin? source = true := by
    rw [← rawSourceThinIndexPairs_all_accept_physical_iff source]
    exact hthinPhysical
  have hdegreeSemantic : ExecutableSourceEncoding.Raw.sourceDegreeFive? source = true :=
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
  simpa [rawEncodedKMSRawRelationWordsDirect, rawEncodedKMSRawRelationWords, hcardMachine,
    hthinSemantic, hdegreeSemantic, T] using
    (rawCandidatePairWordsFromDirectScan?_eq_of_card (ell := ell) T)

/-- The relation instance represented by the executable raw word stream. -/
def rawEncodedKMSRawRelationTable
    {n m ell k : ℕ} (hell : 1 ≤ ell) (source : SourceBitString n m) :
    Finset (RawRelationSlotRuntimeWord m ell k) :=
  (rawEncodedKMSRawRelationWords hell source).toFinset

def rawEncodedKMSRawRelationTableDirect
    {n m ell k : ℕ} (hell : 1 ≤ ell) (source : SourceBitString n m) :
    Finset (RawRelationSlotRuntimeWord m ell k) :=
  (rawEncodedKMSRawRelationWordsDirect (ell := ell) (k := k) hell source).toFinset

theorem rawEncodedKMSRawRelationTableDirect_eq_of_valid
    {n m ell k : ℕ} (hell : 1 ≤ ell) (source : SourceBitString n m)
    (hcardMachine : rawSourceRowsCardMachineValid? source = true)
    (hthinPhysical : rawSourceThinPhysical? source = true)
    (hdegreePhysical : rawSourceDegreePhysical? source = true) :
    rawEncodedKMSRawRelationTableDirect (ell := ell) (k := k) hell source =
      rawEncodedKMSRawRelationTable (ell := ell) (k := k) hell source := by
  unfold rawEncodedKMSRawRelationTableDirect rawEncodedKMSRawRelationTable
  rw [rawEncodedKMSRawRelationWordsDirect_eq_of_valid (ell := ell) (k := k) hell source
    hcardMachine hthinPhysical hdegreePhysical]

/-! ## First-order fixed-width output wire

The reference wire uses `Fin (words.length * w) ≃ Fin words.length × Fin w`.  That equivalence is
proof-producing, so it is suitable for the semantic reference but not for the direct evaluator.
The following row-major serializer keeps the same order with only natural-number division and
remainder.  Its input is already a list of bit lists, so duplicate elimination uses the computable
`DecidableEq (List Bool)` instance rather than equality of functions. -/

def rawFixedWidthWordsEncodeBits {w : ℕ} (words : List (List Bool)) : List Bool :=
  List.ofFn (fun q : Fin (words.length * w) =>
    (words.getD (q.val / w) (List.ofFn (fixedWidthWordDefault w))).getD (q.val % w) false)

theorem rawFixedWidthWordsEncodeBits_map_ofFn_eq {w : ℕ}
    (words : List (Fin w → Bool)) :
    rawFixedWidthWordsEncodeBits (w := w) (words.map List.ofFn) =
      List.ofFn (fixedWidthWordsEncode (w := w) words) := by
  apply List.ext_getElem
  · simp [rawFixedWidthWordsEncodeBits]
  · intro i hleft hright
    have hi : i < words.length * w := by
      simpa [rawFixedWidthWordsEncodeBits] using hleft
    by_cases hw : w = 0
    · subst w
      have hi0 : i < 0 := by simpa using hi
      omega
    · have hwpos : 0 < w := Nat.pos_of_ne_zero hw
      simp only [rawFixedWidthWordsEncodeBits, List.getElem_ofFn, List.length_ofFn]
      simp only [fixedWidthWordsEncode, finProdFinEquiv_symm_apply, List.getD_map]
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      rw [dite_eq_left (Nat.mod_lt _ hwpos)]
      simp only [Fin.divNat, Fin.modNat]
      rfl

theorem rawListOfFn_mem_map_iff {w : ℕ} (word : Fin w → Bool)
    (words : List (Fin w → Bool)) :
    List.ofFn word ∈ words.map List.ofFn ↔ word ∈ words := by
  induction words with
  | nil => simp
  | cons x xs ih =>
      simp only [List.mem_cons, List.mem_map]
      constructor
      · rintro ⟨y, hy, hEq⟩
        rcases hy with hxy | hy
        · exact Or.inl ((List.ofFn_injective hEq).symm.trans hxy)
        · exact Or.inr (ih.mp (List.mem_map.mpr ⟨y, hy, hEq⟩))
      · intro h
        rcases h with hax | h
        · exact ⟨x, Or.inl rfl, congrArg List.ofFn hax.symm⟩
        · exact ⟨word, Or.inr h, rfl⟩

theorem rawListOfFn_dedup_map_eq {w : ℕ} (words : List (Fin w → Bool)) :
    (words.map List.ofFn).dedup = (words.dedup).map List.ofFn := by
  induction words with
  | nil => rfl
  | cons word words ih =>
      simp only [List.dedup_cons, List.map_cons]
      by_cases h : word ∈ words
      · have h' : List.ofFn word ∈ words.map List.ofFn :=
          (rawListOfFn_mem_map_iff word words).2 h
        simp [h, h']
        exact ih
      · have h' : List.ofFn word ∉ words.map List.ofFn := by
          intro hmem
          apply h
          exact (rawListOfFn_mem_map_iff word words).1 hmem
        simp [h, h']
        exact ih

theorem rawFixedWidthWordsEncodeBits_map_ofFn_dedup_eq {w : ℕ}
    (words : List (Fin w → Bool)) :
    rawFixedWidthWordsEncodeBits (w := w) ((words.map List.ofFn).dedup) =
      List.ofFn (fixedWidthWordsEncode (w := w) (words.dedup)) := by
  rw [rawListOfFn_dedup_map_eq]
  exact rawFixedWidthWordsEncodeBits_map_ofFn_eq words.dedup

theorem fixedWidthWordsDecode_dedup_encode_toFinset {w : ℕ}
    (words : List (Fin w → Bool)) :
    (fixedWidthWordsDecode words.dedup.length w
      (fixedWidthWordsEncode words.dedup)).toFinset = words.toFinset := by
  rw [fixedWidthWordsDecode_encode]
  apply List.toFinset.ext
  intro word
  simp

theorem rawEncodedKMSRawRelationWire_decode_toFinset
    {n m ell k : ℕ} (hell : 1 ≤ ell) (source : SourceBitString n m) :
    (fixedWidthWordsDecode
      (rawEncodedKMSRawRelationWords hell source).dedup.length
      (2 * ((m + 2 ^ (3 * k)) + 2 ^ ell))
      (fixedWidthWordsEncode
        ((rawEncodedKMSRawRelationWords hell source).dedup))).toFinset =
      rawEncodedKMSRawRelationTable hell source := by
  rw [fixedWidthWordsDecode_encode]
  apply List.toFinset.ext
  intro word
  simp

/-- The total encoded UniqueGames.KMS output in raw coordinates.  The source-length check is kept outside the
validation table so malformed self-delimiting payloads are rejected before any source padding can
be observed. -/
def rawEncodedKMSRawOutput {ell k : ℕ} (hell : 1 ≤ ell) (input : List Bool) : List Bool :=
  match rawSourceThinDecodeInput input with
  | none => []
  | some (n, m, source) =>
      if hlength : source.length = m * (n + 1) then
        let bits := rawSourceBitsOfList n m source
        List.ofFn (fixedWidthWordsEncode (w := 2 * ((m + 2 ^ (3 * k)) + 2 ^ ell))
          ((rawEncodedKMSRawRelationWords (ell := ell) (k := k) hell bits).dedup))
      else []

/-- A total raw-output evaluator whose valid branch uses only the explicit Boolean source checks and
    the proof-free ordered relation-word stream. -/
def rawEncodedKMSRawOutputDirect {ell k : ℕ} (hell : 1 ≤ ell) (input : List Bool) : List Bool :=
  match rawSourceThinDecodeInput input with
  | none => []
  | some (n, m, source) =>
      if source.length = m * (n + 1) then
        let bits := rawSourceBitsOfList n m source
        if rawSourceRowsCardMachineValid? bits = true then
          if ExecutableSourceEncoding.Raw.sourcePairwiseThin? bits = true then
            if ExecutableSourceEncoding.Raw.sourceDegreeFive? bits = true then
              rawFixedWidthWordsEncodeBits
                (w := 2 * ((m + 2 ^ (3 * k)) + 2 ^ ell))
                ((rawEncodedKMSRawRelationWordBitsDirect (ell := ell) (k := k) hell bits).dedup)
            else []
          else []
        else []
      else []

theorem rawEncodedKMSRawOutputDirect_eq_rawEncodedKMSRawOutput
    {ell k : ℕ} (hell : 1 ≤ ell) (input : List Bool) :
    rawEncodedKMSRawOutputDirect (ell := ell) (k := k) hell input =
      rawEncodedKMSRawOutput (ell := ell) (k := k) hell input := by
  unfold rawEncodedKMSRawOutputDirect rawEncodedKMSRawOutput
  cases hdecode : rawSourceThinDecodeInput input with
  | none =>
      rfl
  | some value =>
      obtain ⟨n, m, source⟩ := value
      simp only
      by_cases hlength : source.length = m * (n + 1)
      · simp only [hlength, ↓reduceIte]
        by_cases hcard : rawSourceRowsCardMachineValid?
            (rawSourceBitsOfList n m source) = true
        · by_cases hthin : ExecutableSourceEncoding.Raw.sourcePairwiseThin?
              (rawSourceBitsOfList n m source) = true
          · by_cases hdegree : ExecutableSourceEncoding.Raw.sourceDegreeFive?
                (rawSourceBitsOfList n m source) = true
            · have hthinPhysical : rawSourceThinPhysical?
                  (rawSourceBitsOfList n m source) = true := by
                rw [rawSourceThinIndexPairs_all_accept_physical_iff]
                exact hthin
              have hdegreePhysical : rawSourceDegreePhysical?
                  (rawSourceBitsOfList n m source) = true :=
                (rawSourceDegreePhysical?_iff _).2 hdegree
              have hword := rawEncodedKMSRawRelationWordsDirect_eq_of_valid
                (ell := ell) (k := k) hell (rawSourceBitsOfList n m source)
                hcard hthinPhysical hdegreePhysical
              simp only [hcard, hthin, hdegree, ↓reduceIte,
                rawEncodedKMSRawRelationWordBitsDirect]
              rw [hword]
              exact rawFixedWidthWordsEncodeBits_map_ofFn_dedup_eq
                (rawEncodedKMSRawRelationWords (ell := ell) (k := k) hell
                  (rawSourceBitsOfList n m source))
            · simp [rawEncodedKMSRawRelationWords, hcard, hthin, hdegree]
          · simp [rawEncodedKMSRawRelationWords, hcard, hthin]
        · simp [rawEncodedKMSRawRelationWords, hcard]
      · simp [hlength]

/-- On a physically valid source, the total raw table is exactly the validated raw scan stream
after duplicate elimination. -/
theorem rawEncodedKMSRawRelationTable_eq_rawScan_of_valid
    {n m ell k : ℕ} (hell : 1 ≤ ell) (source : SourceBitString n m)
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
    rawEncodedKMSRawRelationTable hell source =
      (rawCandidatePairWordsFromRawScan? (k := k) (ell := ell) T).toFinset := by
  dsimp only
  have hthinSemantic : ExecutableSourceEncoding.Raw.sourcePairwiseThin? source = true := by
    rw [← rawSourceThinIndexPairs_all_accept_physical_iff source]
    exact hthinPhysical
  have hdegreeSemantic : ExecutableSourceEncoding.Raw.sourceDegreeFive? source = true :=
    (rawSourceDegreePhysical?_iff source).1 hdegreePhysical
  simp [rawEncodedKMSRawRelationTable, rawEncodedKMSRawRelationWords,
    hcardMachine, hthinSemantic, hdegreeSemantic]

/-- The total raw-coordinate map exposes the executable raw word stream on a correctly sized
source wire. -/
theorem rawEncodedKMSRawOutput_rawSourceThinInputWord_of_valid
    {n m ell k : ℕ} (hell : 1 ≤ ell) (bits : SourceBitString n m) :
    rawEncodedKMSRawOutput (ell := ell) (k := k) hell (rawSourceThinInputWord bits) =
      List.ofFn (fixedWidthWordsEncode (w := 2 * ((m + 2 ^ (3 * k)) + 2 ^ ell))
        ((rawEncodedKMSRawRelationWords (ell := ell) (k := k) hell bits).dedup)) := by
  unfold rawEncodedKMSRawOutput
  rw [rawSourceThinInputWord_decodeInput]
  have hlength : (List.ofFn bits).length = m * (n + 1) := by simp
  simp [hlength]
  rw [rawSourceBitsOfList_ofFn]

theorem rawEncodedKMSRawOutput_rawSourceThinInputWord_of_valid_direct
    {n m ell k : ℕ} (hell : 1 ≤ ell) (bits : SourceBitString n m)
    (hcardMachine : rawSourceRowsCardMachineValid? bits = true)
    (hthinPhysical : rawSourceThinPhysical? bits = true)
    (hdegreePhysical : rawSourceDegreePhysical? bits = true) :
    rawEncodedKMSRawOutput (ell := ell) (k := k) hell (rawSourceThinInputWord bits) =
      List.ofFn (fixedWidthWordsEncode (w := 2 * ((m + 2 ^ (3 * k)) + 2 ^ ell))
        ((rawEncodedKMSRawRelationWordsDirect (ell := ell) (k := k) hell bits).dedup)) := by
  rw [rawEncodedKMSRawOutput_rawSourceThinInputWord_of_valid]
  rw [rawEncodedKMSRawRelationWordsDirect_eq_of_valid (ell := ell) (k := k) hell bits
    hcardMachine hthinPhysical hdegreePhysical]

/-- The raw encoded map has empty output when any physical source-promise check fails. -/
theorem rawEncodedKMSRawOutput_rawSourceThinInputWord_eq_empty_of_invalid
    {n m ell k : ℕ} (hell : 1 ≤ ell) (bits : SourceBitString n m)
    (hinvalid : rawSourceRowsCardMachineValid? bits ≠ true ∨
      rawSourceThinPhysical? bits ≠ true ∨ rawSourceDegreePhysical? bits ≠ true) :
    rawEncodedKMSRawOutput (ell := ell) (k := k) hell (rawSourceThinInputWord bits) = [] := by
  unfold rawEncodedKMSRawOutput
  rw [rawSourceThinInputWord_decodeInput]
  have hlength : (List.ofFn bits).length = m * (n + 1) := by simp
  simp [hlength]
  rw [rawSourceBitsOfList_ofFn]
  rcases hinvalid with hcard | hthin | hdegree
  · simp [rawEncodedKMSRawRelationWords, hcard]
  · have hthinSemantic : ExecutableSourceEncoding.Raw.sourcePairwiseThin? bits ≠ true := by
      intro h
      apply hthin
      rw [rawSourceThinIndexPairs_all_accept_physical_iff bits]
      exact h
    simp [rawEncodedKMSRawRelationWords, hthinSemantic]
  · have hdegreeSemantic : ExecutableSourceEncoding.Raw.sourceDegreeFive? bits ≠ true := by
      intro h
      apply hdegree
      exact (rawSourceDegreePhysical?_iff bits).2 h
    simp [rawEncodedKMSRawRelationWords, hdegreeSemantic]

end ComputationalEncoding
end UniqueGames.KMS
