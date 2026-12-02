import UniqueGames.KMS.Raw.Transport.EncodedMap

/-!
# UniqueGames.KMS: ordered raw relation-word stream

The validated raw output keeps the ordered candidate/cube scan until the final list `dedup`.  The
raw runtime accumulates a `Finset`, which is adequate for set transport but does not determine
the paper-facing wire order.  This leaf isolates the ordered stream boundary: its pending carrier is
an explicit list of optional raw words, and its terminal output is the same list `dedup` used by the
first-order serializer.

The ordered stream specifies the input and output of a dynamic-tape evaluator.
The order matters because the wire keeps the last occurrence of each word.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open ExecutableSourceEncoding
open UniqueGames.KMS.ExecutableCandidateEnumeration
open PCP.BGHSV05

noncomputable section

inductive RawOrderedRelationWordStreamState (α : Type) where
  | running (pending : List (Option α)) (emitted : List α)
  | halted (emitted : List α)

def rawOrderedRelationWordStreamStep {α : Type} [DecidableEq α] :
    RawOrderedRelationWordStreamState α → RawOrderedRelationWordStreamState α
  | .running [] emitted => .halted emitted.dedup
  | .running (word :: pending) emitted =>
      .running pending (emitted ++ word.toList)
  | .halted emitted => .halted emitted

def rawOrderedRelationWordStreamRun {α : Type} [DecidableEq α] :
    ℕ → RawOrderedRelationWordStreamState α → RawOrderedRelationWordStreamState α
  | 0, state => state
  | steps + 1, state =>
      rawOrderedRelationWordStreamRun steps
        (rawOrderedRelationWordStreamStep state)

theorem rawOrderedRelationWordStreamRun_pending_eq_dedup
    {α : Type} [DecidableEq α]
    (pending : List (Option α)) (emitted : List α) :
    rawOrderedRelationWordStreamRun (pending.length + 1)
        (.running pending emitted) =
      .halted (emitted ++ pending.filterMap id).dedup := by
  induction pending generalizing emitted with
  | nil =>
      simp [rawOrderedRelationWordStreamRun, rawOrderedRelationWordStreamStep]
  | cons word pending ih =>
      change rawOrderedRelationWordStreamRun (pending.length + 1)
          (rawOrderedRelationWordStreamStep (.running (word :: pending) emitted)) = _
      simp only [rawOrderedRelationWordStreamStep]
      rw [ih]
      cases word <;> simp [List.append_assoc]

theorem rawOrderedRelationWordStreamRun_initial_eq_dedup
    {α : Type} [DecidableEq α]
    (pending : List (Option α)) :
    rawOrderedRelationWordStreamRun (pending.length + 1)
        (.running pending []) =
      .halted (pending.filterMap id).dedup := by
  simpa using rawOrderedRelationWordStreamRun_pending_eq_dedup pending []

def rawOrderedRelationWordOptions
    {n m ell k : ℕ} (hell : 1 ≤ ell) (source : SourceBitString n m) :
    List (Option (List Bool)) :=
  let slots := rawCandidatePairScanSlots
    (n := n) (m := m) (ell := ell) (k := k)
    (ExecutableSourceEncoding.Raw.sourceTableDecode source)
  (rawRelationSlotWireBuffers source slots).map
    (fun buffer =>
      (rawRelationSlotRuntimeRawWord? (n := n) (m := m) (ell := ell) (k := k) buffer).map List.ofFn)

def rawOrderedRelationWordStreamInitial
    {n m ell k : ℕ} (hell : 1 ≤ ell) (source : SourceBitString n m) :
    RawOrderedRelationWordStreamState (List Bool) :=
  .running (rawOrderedRelationWordOptions (k := k) hell source) []

def rawOrderedRelationWordStreamWire
    {n m ell k : ℕ} (hell : 1 ≤ ell) (source : SourceBitString n m) : List Bool :=
  match rawOrderedRelationWordStreamRun
      ((rawOrderedRelationWordOptions (k := k) hell source).length + 1)
      (rawOrderedRelationWordStreamInitial (k := k) hell source) with
  | .running _ _ => []
  | .halted words =>
      rawFixedWidthWordsEncodeBits
        (w := 2 * ((m + 2 ^ (3 * k)) + 2 ^ ell)) words

theorem rawOrderedRelationWordOptions_filterMap_eq_directBits
    {n m ell k : ℕ} (hell : 1 ≤ ell) (source : SourceBitString n m)
    (hcardMachine : rawSourceRowsCardMachineValid? source = true)
    (hthinPhysical : rawSourceThinPhysical? source = true)
    (hdegreePhysical : rawSourceDegreePhysical? source = true) :
      (rawOrderedRelationWordOptions (ell := ell) (k := k) hell source).filterMap id =
      rawEncodedKMSRawRelationWordBitsDirect (ell := ell) (k := k) hell source := by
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
  have hmap : ∀ {α β γ : Type} (xs : List α) (f : α → Option β) (g : β → γ),
      (xs.map (fun x => (f x).map g)).filterMap id =
        List.map g (xs.filterMap f) := by
    intro α β γ xs f g
    induction xs with
    | nil => simp
    | cons x xs ih =>
        have ih' :
            List.filterMap (fun x => Option.map g (f x)) xs =
              List.map g (List.filterMap f xs) := by
          simpa only [List.filterMap_map, Function.comp_apply, id_eq] using ih
        cases h : f x with
        | none => simp [h, ih']
        | some y => simp [h, ih']
  have hoptions :
      (rawOrderedRelationWordOptions (ell := ell) (k := k) hell source).filterMap id =
        List.map List.ofFn
          ((rawRelationSlotWireBuffers source slots).filterMap
            (rawRelationSlotRuntimeRawWord? (n := n) (m := m) (ell := ell) (k := k))) := by
    simpa [rawOrderedRelationWordOptions, slots] using
      (hmap (rawRelationSlotWireBuffers source slots)
        (rawRelationSlotRuntimeRawWord? (n := n) (m := m) (ell := ell) (k := k))
        List.ofFn)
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
  calc
    (rawOrderedRelationWordOptions (ell := ell) (k := k) hell source).filterMap id =
        List.map List.ofFn
          ((rawRelationSlotWireBuffers source slots).filterMap
            (rawRelationSlotRuntimeRawWord? (n := n) (m := m) (ell := ell) (k := k))) := hoptions
    _ = List.map List.ofFn
          (slots.filterMap (fun slot =>
            rawRelationSlotRuntimeRawWord? (n := n) (m := m) (ell := ell) (k := k)
              (rawRelationSlotWireDecode
                (n := n) (m := m) (ell := ell) (k := k)
                (fun i => (rawRelationSlotWireInput
                  (n := n) (m := m) (ell := ell) (k := k) source slot).getD i.val false)))) := by
      rw [hbuffers]
    _ = List.map List.ofFn
          (rawCandidatePairWordsFromRawScan? (k := k) (ell := ell) T) := by
      rw [hsource]
    _ = rawEncodedKMSRawRelationWordBitsDirect (ell := ell) (k := k) hell source := by
      rw [rawEncodedKMSRawRelationWordBitsDirect,
        rawEncodedKMSRawRelationWordsDirect]
      exact (congrArg (List.map List.ofFn)
        (rawCandidatePairWordsFromDirectScan?_eq_of_card (ell := ell) T)).symm

theorem rawOrderedRelationWordStreamWire_eq_direct
    {n m ell k : ℕ} (hell : 1 ≤ ell) (source : SourceBitString n m)
    (hcardMachine : rawSourceRowsCardMachineValid? source = true)
    (hthinPhysical : rawSourceThinPhysical? source = true)
    (hdegreePhysical : rawSourceDegreePhysical? source = true) :
      rawOrderedRelationWordStreamWire (ell := ell) (k := k) hell source =
      rawFixedWidthWordsEncodeBits
        (w := 2 * ((m + 2 ^ (3 * k)) + 2 ^ ell))
        (rawEncodedKMSRawRelationWordBitsDirect (ell := ell) (k := k) hell source).dedup := by
  rw [rawOrderedRelationWordStreamWire]
  rw [show rawOrderedRelationWordStreamInitial (k := k) hell source =
      .running (rawOrderedRelationWordOptions (k := k) hell source) [] by rfl]
  rw [rawOrderedRelationWordStreamRun_initial_eq_dedup]
  rw [rawOrderedRelationWordOptions_filterMap_eq_directBits
    hell source hcardMachine hthinPhysical hdegreePhysical]

/-- The total encoded-input raw wire obtained by following the ordered candidate/cube stream.
Malformed encodings and failed source promises are rejected before the ordered stream is entered;
on the valid branch, the stream retains scan order until its terminal `dedup` and fixed-width
serialization step. -/
def rawEncodedKMSRawOrderedOutput {ell k : ℕ} (hell : 1 ≤ ell) (input : List Bool) : List Bool :=
  match rawSourceThinDecodeInput input with
  | none => []
  | some (n, m, source) =>
      if source.length = m * (n + 1) then
        let bits := rawSourceBitsOfList n m source
        if rawSourceRowsCardMachineValid? bits = true then
          if ExecutableSourceEncoding.Raw.sourcePairwiseThin? bits = true then
            if ExecutableSourceEncoding.Raw.sourceDegreeFive? bits = true then
              rawOrderedRelationWordStreamWire (ell := ell) (k := k) hell bits
            else []
          else []
        else []
      else []

/-- The ordered raw terminal wire is extensionally the proof-free raw evaluator on every input. -/
theorem rawEncodedKMSRawOrderedOutput_eq_direct
    {ell k : ℕ} (hell : 1 ≤ ell) (input : List Bool) :
    rawEncodedKMSRawOrderedOutput (ell := ell) (k := k) hell input =
      rawEncodedKMSRawOutputDirect (ell := ell) (k := k) hell input := by
  unfold rawEncodedKMSRawOrderedOutput rawEncodedKMSRawOutputDirect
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
        · simp only [hcard, ↓reduceIte]
          by_cases hthin : ExecutableSourceEncoding.Raw.sourcePairwiseThin?
                (rawSourceBitsOfList n m source) = true
          · simp only [hthin, ↓reduceIte]
            by_cases hdegree : ExecutableSourceEncoding.Raw.sourceDegreeFive?
                  (rawSourceBitsOfList n m source) = true
            · simp only [hdegree, ↓reduceIte]
              have hthinPhysical : rawSourceThinPhysical?
                    (rawSourceBitsOfList n m source) = true := by
                rw [rawSourceThinIndexPairs_all_accept_physical_iff]
                exact hthin
              have hdegreePhysical : rawSourceDegreePhysical?
                    (rawSourceBitsOfList n m source) = true :=
                (rawSourceDegreePhysical?_iff _).2 hdegree
              exact rawOrderedRelationWordStreamWire_eq_direct
                hell (rawSourceBitsOfList n m source)
                hcard hthinPhysical hdegreePhysical
            · simp [hdegree]
          · simp [hthin]
        · simp [hcard]
      · simp [hlength]

end
end ComputationalEncoding
end UniqueGames.KMS
