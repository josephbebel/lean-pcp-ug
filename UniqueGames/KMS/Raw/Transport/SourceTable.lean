import UniqueGames.KMS.Raw.Transport.CanonicalWords

/-!
# UniqueGames.KMS: proof-free source-to-relation-table phase

This leaf composes the Boolean source-validity checks with the fixed-width ordered slot carrier.
The state retains only the source wire, a cursor over the source-derived slot buffers, and the
deduplicated fixed-width word set.  Rejection produces no table, while a valid source reaches the
exact ordered `filterMap`/`toFinset` endpoint consumed by the relation-table transport.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open ExecutableSourceEncoding
open UniqueGames.KMS.ExecutableCandidateEnumeration
open PCP.BGHSV05

noncomputable section

inductive RawFiniteSourceRelationTableState (n m ell k : ℕ) where
  | checkCard (source : Fin (m * (n + 1)) → Bool) :
      RawFiniteSourceRelationTableState n m ell k
  | checkThin (source : Fin (m * (n + 1)) → Bool) :
      RawFiniteSourceRelationTableState n m ell k
  | checkDegree (source : Fin (m * (n + 1)) → Bool) :
      RawFiniteSourceRelationTableState n m ell k
  | scanning (source : Fin (m * (n + 1)) → Bool)
      (cursor : Fin ((rawRelationSlotWireBuffers source
        (rawCandidatePairScanSlots
          (n := n) (m := m) (ell := ell) (k := k)
            (ExecutableSourceEncoding.Raw.sourceTableDecode source))).length + 1))
      (emitted : Finset (RawFixedRelationWord m ell k)) :
      RawFiniteSourceRelationTableState n m ell k
  | halted (result : Option (Finset (RawFixedRelationWord m ell k))) :
      RawFiniteSourceRelationTableState n m ell k
  deriving DecidableEq, Fintype

noncomputable def rawFiniteSourceRelationTableStep
    {n m ell k : ℕ} (hell : 1 ≤ ell) :
    RawFiniteSourceRelationTableState n m ell k →
      RawFiniteSourceRelationTableState n m ell k
  | .checkCard source =>
      if rawSourceRowsCardMachineValid? source = true then
        .checkThin source
      else
        .halted none
  | .checkThin source =>
      if rawSourceThinPhysical? source = true then
        .checkDegree source
      else
        .halted none
  | .checkDegree source =>
      if rawSourceDegreePhysical? source = true then
        .scanning source ⟨0, by simp⟩ ∅
      else
        .halted none
  | .scanning source cursor emitted =>
      let T := ExecutableSourceEncoding.Raw.sourceTableDecode source
      let slots := rawCandidatePairScanSlots
        (n := n) (m := m) (ell := ell) (k := k) T
      let buffers := rawRelationSlotWireBuffers source slots
      if hcursor : cursor.val < buffers.length then
        let buffer := rawRelationSlotWireBuffersAt source slots ⟨cursor.val, hcursor⟩
        let next : Fin (buffers.length + 1) := ⟨cursor.val + 1, by omega⟩
        match rawRelationSlotCanonicalWord? buffer with
        | none => .scanning source next emitted
        | some word => .scanning source next (insert word emitted)
      else
        .halted (some emitted)
  | .halted result => .halted result

def rawFiniteSourceRelationTableInitial
    {n m ell k : ℕ} (source : Fin (m * (n + 1)) → Bool) :
    RawFiniteSourceRelationTableState n m ell k :=
  .checkCard source

def rawFiniteSourceRelationTableRun
    {n m ell k : ℕ} (hell : 1 ≤ ell) :
    ℕ → RawFiniteSourceRelationTableState n m ell k →
      RawFiniteSourceRelationTableState n m ell k
  | 0, state => state
  | steps + 1, state =>
      rawFiniteSourceRelationTableRun hell steps
        (rawFiniteSourceRelationTableStep hell state)

theorem rawFiniteSourceRelationTableStep_checkCard
    {n m ell k : ℕ} (hell : 1 ≤ ell)
    (source : Fin (m * (n + 1)) → Bool)
    (hcard : rawSourceRowsCardMachineValid? source = true) :
    rawFiniteSourceRelationTableStep hell
        (RawFiniteSourceRelationTableState.checkCard
          (n := n) (m := m) (ell := ell) (k := k) source) =
      RawFiniteSourceRelationTableState.checkThin
        (n := n) (m := m) (ell := ell) (k := k) source := by
  simp [rawFiniteSourceRelationTableStep, hcard]

theorem rawFiniteSourceRelationTableStep_checkThin
    {n m ell k : ℕ} (hell : 1 ≤ ell)
    (source : Fin (m * (n + 1)) → Bool)
    (hthin : rawSourceThinPhysical? source = true) :
    rawFiniteSourceRelationTableStep hell
        (RawFiniteSourceRelationTableState.checkThin
          (n := n) (m := m) (ell := ell) (k := k) source) =
      RawFiniteSourceRelationTableState.checkDegree
        (n := n) (m := m) (ell := ell) (k := k) source := by
  simp [rawFiniteSourceRelationTableStep, hthin]

theorem rawFiniteSourceRelationTableStep_checkDegree
    {n m ell k : ℕ} (hell : 1 ≤ ell)
    (source : Fin (m * (n + 1)) → Bool)
    (hdegree : rawSourceDegreePhysical? source = true) :
    rawFiniteSourceRelationTableStep hell
        (RawFiniteSourceRelationTableState.checkDegree
          (n := n) (m := m) (ell := ell) (k := k) source) =
      RawFiniteSourceRelationTableState.scanning
        (n := n) (m := m) (ell := ell) (k := k) source ⟨0, by simp⟩ ∅ := by
  simp [rawFiniteSourceRelationTableStep, hdegree]

theorem rawFiniteSourceRelationTableStep_scanning_eq_carrier
    {n m ell k : ℕ} (hell : 1 ≤ ell)
    (source : Fin (m * (n + 1)) → Bool)
    (cursor : Fin ((rawRelationSlotWireBuffers source
      (rawCandidatePairScanSlots
        (n := n) (m := m) (ell := ell) (k := k)
          (ExecutableSourceEncoding.Raw.sourceTableDecode source))).length + 1))
    (emitted : Finset (RawFixedRelationWord m ell k)) :
    rawFiniteSourceRelationTableStep hell
        (RawFiniteSourceRelationTableState.scanning
          (n := n) (m := m) (ell := ell) (k := k) source cursor emitted) =
      match rawFiniteRelationTableStep
          (N := (rawRelationSlotWireBuffers source
            (rawCandidatePairScanSlots
              (n := n) (m := m) (ell := ell) (k := k)
                (ExecutableSourceEncoding.Raw.sourceTableDecode source))).length)
          (n := n) (m := m) (ell := ell) (k := k)
          (rawRelationSlotWireBuffersAt source
            (rawCandidatePairScanSlots
              (n := n) (m := m) (ell := ell) (k := k)
                (ExecutableSourceEncoding.Raw.sourceTableDecode source)))
          (.running cursor emitted) with
      | .running cursor' emitted' =>
          .scanning source cursor' emitted'
      | .halted table => .halted (some table) := by
  let slots := rawCandidatePairScanSlots
    (n := n) (m := m) (ell := ell) (k := k)
      (ExecutableSourceEncoding.Raw.sourceTableDecode source)
  let buffers := rawRelationSlotWireBuffers source slots
  by_cases hcursor : cursor.val < buffers.length
  · simp only [rawFiniteSourceRelationTableStep, rawFiniteRelationTableStep,
      dite_eq_left]
    have hcursor' : cursor.val <
        (rawRelationSlotWireBuffers source slots).length := by
      simpa [buffers] using hcursor
    have hcursor'' : cursor.val <
        (rawRelationSlotWireBuffers source
          (rawCandidatePairScanSlots
            (n := n) (m := m) (ell := ell) (k := k)
              (ExecutableSourceEncoding.Raw.sourceTableDecode source))).length := by
      simpa [slots] using hcursor'
    cases hword : rawRelationSlotCanonicalWord?
        (rawRelationSlotWireBuffersAt source slots ⟨cursor.val, hcursor'⟩) with
    | none =>
        have hword' : rawRelationSlotCanonicalWord?
            (rawRelationSlotWireBuffersAt source
              (rawCandidatePairScanSlots
                (n := n) (m := m) (ell := ell) (k := k)
                  (ExecutableSourceEncoding.Raw.sourceTableDecode source))
              ⟨cursor.val, hcursor''⟩) = none := by
          simpa [slots] using hword
        simp only [dite_eq_left hcursor'', hword']
    | some word =>
        have hword' : rawRelationSlotCanonicalWord?
            (rawRelationSlotWireBuffersAt source
              (rawCandidatePairScanSlots
                (n := n) (m := m) (ell := ell) (k := k)
                  (ExecutableSourceEncoding.Raw.sourceTableDecode source))
              ⟨cursor.val, hcursor''⟩) = some word := by
          simpa [slots] using hword
        simp only [dite_eq_left hcursor'', hword']
  · simp only [rawFiniteSourceRelationTableStep, rawFiniteRelationTableStep,
      dite_eq_right]
    have hcursor' : ¬ cursor.val <
        (rawRelationSlotWireBuffers source slots).length := by
      simpa [buffers] using hcursor
    have hcursor'' : ¬ cursor.val <
        (rawRelationSlotWireBuffers source
          (rawCandidatePairScanSlots
            (n := n) (m := m) (ell := ell) (k := k)
              (ExecutableSourceEncoding.Raw.sourceTableDecode source))).length := by
      simpa [slots] using hcursor'
    simp only [dite_eq_right hcursor'']

theorem rawFiniteSourceRelationTableRun_halted
    {n m ell k : ℕ} (hell : 1 ≤ ell) (steps : ℕ)
    (result : Option (Finset (RawFixedRelationWord m ell k))) :
    rawFiniteSourceRelationTableRun hell steps
        (RawFiniteSourceRelationTableState.halted
          (n := n) (m := m) (ell := ell) (k := k) result) =
      .halted result := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
      simpa [rawFiniteSourceRelationTableRun,
        rawFiniteSourceRelationTableStep] using ih

theorem rawFiniteRelationTableRun_halted
    {N n m ell k : ℕ} (hell : 1 ≤ ell)
    (buffers : Fin N → RawRelationSlotWireBuffer n m ell k)
    (steps : ℕ) (table : Finset (RawFixedRelationWord m ell k)) :
    rawFiniteRelationTableRun hell buffers steps
        (.halted table) = .halted table := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
      simpa [rawFiniteRelationTableRun, rawFiniteRelationTableStep] using ih

theorem rawFiniteSourceRelationTableRun_scanning_eq_carrier
    {n m ell k : ℕ} (hell : 1 ≤ ell)
    (source : Fin (m * (n + 1)) → Bool) (steps : ℕ)
    (cursor : Fin ((rawRelationSlotWireBuffers source
      (rawCandidatePairScanSlots
        (n := n) (m := m) (ell := ell) (k := k)
          (ExecutableSourceEncoding.Raw.sourceTableDecode source))).length + 1))
    (emitted : Finset (RawFixedRelationWord m ell k)) :
    rawFiniteSourceRelationTableRun hell steps
        (RawFiniteSourceRelationTableState.scanning
          (n := n) (m := m) (ell := ell) (k := k) source cursor emitted) =
      match rawFiniteRelationTableRun hell
          (rawRelationSlotWireBuffersAt source
            (rawCandidatePairScanSlots
              (n := n) (m := m) (ell := ell) (k := k)
                (ExecutableSourceEncoding.Raw.sourceTableDecode source)))
          steps (.running cursor emitted) with
      | .running cursor' emitted' =>
          .scanning source cursor' emitted'
      | .halted table => .halted (some table) := by
  induction steps generalizing cursor emitted with
  | zero => rfl
  | succ steps ih =>
      rw [rawFiniteSourceRelationTableRun, rawFiniteRelationTableRun]
      rw [rawFiniteSourceRelationTableStep_scanning_eq_carrier]
      cases hstep : rawFiniteRelationTableStep
          (N := (rawRelationSlotWireBuffers source
            (rawCandidatePairScanSlots
              (n := n) (m := m) (ell := ell) (k := k)
                (ExecutableSourceEncoding.Raw.sourceTableDecode source))).length)
          (n := n) (m := m) (ell := ell) (k := k)
          (rawRelationSlotWireBuffersAt source
            (rawCandidatePairScanSlots
              (n := n) (m := m) (ell := ell) (k := k)
                (ExecutableSourceEncoding.Raw.sourceTableDecode source)))
          (.running cursor emitted) with
      | running cursor' emitted' =>
          simp only [hstep]
          exact ih (cursor := cursor') (emitted := emitted')
      | halted table =>
          simp only [hstep]
          rw [rawFiniteSourceRelationTableRun_halted,
            rawFiniteRelationTableRun_halted]

theorem rawFiniteSourceRelationTableRun_scanning_initial_eq_words
    {n m ell k : ℕ} (hell : 1 ≤ ell)
    (source : Fin (m * (n + 1)) → Bool) :
    let slots := rawCandidatePairScanSlots
      (n := n) (m := m) (ell := ell) (k := k)
        (ExecutableSourceEncoding.Raw.sourceTableDecode source)
    let buffers := rawRelationSlotWireBuffers source slots
    rawFiniteSourceRelationTableRun hell
        (buffers.length + 1)
        (RawFiniteSourceRelationTableState.scanning
          (n := n) (m := m) (ell := ell) (k := k) source ⟨0, by simp [buffers]⟩ ∅) =
      .halted (some (List.toFinset (rawRelationSlotCanonicalWords? buffers))) := by
  dsimp
  have hrun := rawFiniteSourceRelationTableRun_scanning_eq_carrier
    (n := n) (m := m) (ell := ell) (k := k) hell source
    ((rawRelationSlotWireBuffers source
      (rawCandidatePairScanSlots
        (n := n) (m := m) (ell := ell) (k := k)
          (ExecutableSourceEncoding.Raw.sourceTableDecode source))).length + 1)
    ⟨0, by simp⟩ ∅
  have hzero :
      (0 : Fin ((rawRelationSlotWireBuffers source
        (rawCandidatePairScanSlots
          (n := n) (m := m) (ell := ell) (k := k)
            (ExecutableSourceEncoding.Raw.sourceTableDecode source))).length + 1)) =
        ⟨0, by simp⟩ := by
    apply Fin.ext
    rfl
  rw [hzero, hrun]
  have hcarrier := rawFiniteRelationTableRun_initial_eq_canonicalWords_toFinset
    (n := n) (m := m) (ell := ell) (k := k) hell source
    (rawCandidatePairScanSlots
      (n := n) (m := m) (ell := ell) (k := k)
        (ExecutableSourceEncoding.Raw.sourceTableDecode source))
  simp only [rawFiniteRelationTableInitial] at hcarrier
  rw [hcarrier]

theorem rawFiniteSourceRelationTableRun_add
    {n m ell k : ℕ} (hell : 1 ≤ ell) (a b : ℕ)
    (state : RawFiniteSourceRelationTableState n m ell k) :
    rawFiniteSourceRelationTableRun hell (a + b) state =
      rawFiniteSourceRelationTableRun hell b
        (rawFiniteSourceRelationTableRun hell a state) := by
  induction a generalizing state with
  | zero => simp [rawFiniteSourceRelationTableRun]
  | succ a ih =>
      simpa [Nat.succ_add, rawFiniteSourceRelationTableRun] using
        ih (state := rawFiniteSourceRelationTableStep hell state)

noncomputable def rawFiniteSourceRelationTableTransitionCount
    {n m ell k : ℕ} (source : Fin (m * (n + 1)) → Bool) : ℕ :=
  if rawSourceRowsCardMachineValid? source = true then
    if rawSourceThinPhysical? source = true then
      if rawSourceDegreePhysical? source = true then
        3 + ((rawRelationSlotWireBuffers source
          (rawCandidatePairScanSlots
            (n := n) (m := m) (ell := ell) (k := k)
              (ExecutableSourceEncoding.Raw.sourceTableDecode source))).length + 1)
      else 3
    else 2
  else 1

theorem rawFiniteSourceRelationTableTransitionCount_eq_valid
    {n m ell k : ℕ} (source : Fin (m * (n + 1)) → Bool)
    (hcard : rawSourceRowsCardMachineValid? source = true)
    (hthin : rawSourceThinPhysical? source = true)
    (hdegree : rawSourceDegreePhysical? source = true) :
    rawFiniteSourceRelationTableTransitionCount (ell := ell) (k := k) source =
      3 + ((rawRelationSlotWireBuffers source
        (rawCandidatePairScanSlots
          (n := n) (m := m) (ell := ell) (k := k)
            (ExecutableSourceEncoding.Raw.sourceTableDecode source))).length + 1) := by
  simp [rawFiniteSourceRelationTableTransitionCount, hcard, hthin, hdegree]

theorem rawFiniteSourceRelationTableRun_initial_eq_words
    {n m ell k : ℕ} (hell : 1 ≤ ell)
    (source : Fin (m * (n + 1)) → Bool) :
    let slots := rawCandidatePairScanSlots
      (n := n) (m := m) (ell := ell) (k := k)
        (ExecutableSourceEncoding.Raw.sourceTableDecode source)
    let buffers := rawRelationSlotWireBuffers source slots
    rawFiniteSourceRelationTableRun hell
        (rawFiniteSourceRelationTableTransitionCount (ell := ell) (k := k) source)
        (rawFiniteSourceRelationTableInitial source) =
      if hcard : rawSourceRowsCardMachineValid? source = true then
        if hthin : rawSourceThinPhysical? source = true then
          if hdegree : rawSourceDegreePhysical? source = true then
            .halted (some (List.toFinset (rawRelationSlotCanonicalWords? buffers)))
          else .halted none
        else .halted none
      else .halted none := by
  classical
  dsimp
  by_cases hcard : rawSourceRowsCardMachineValid? source = true
  · by_cases hthin : rawSourceThinPhysical? source = true
    · by_cases hdegree : rawSourceDegreePhysical? source = true
      · have hpre :
            rawFiniteSourceRelationTableRun
                (n := n) (m := m) (ell := ell) (k := k) hell 3
                (rawFiniteSourceRelationTableInitial
                  (n := n) (m := m) (ell := ell) (k := k) source) =
              RawFiniteSourceRelationTableState.scanning
                (n := n) (m := m) (ell := ell) (k := k) source
                ⟨0, by simp⟩ ∅ := by
          simp [rawFiniteSourceRelationTableRun,
            rawFiniteSourceRelationTableStep,
            rawFiniteSourceRelationTableInitial, hcard, hthin, hdegree]
        rw [rawFiniteSourceRelationTableTransitionCount_eq_valid
          (ell := ell) (k := k) source hcard hthin hdegree]
        rw [rawFiniteSourceRelationTableRun_add
          (n := n) (m := m) (ell := ell) (k := k) hell 3
          ((rawRelationSlotWireBuffers source
            (rawCandidatePairScanSlots
              (n := n) (m := m) (ell := ell) (k := k)
                (ExecutableSourceEncoding.Raw.sourceTableDecode source))).length + 1)
          (rawFiniteSourceRelationTableInitial
            (n := n) (m := m) (ell := ell) (k := k) source)]
        rw [hpre]
        simp only [hcard, hthin, hdegree]
        exact rawFiniteSourceRelationTableRun_scanning_initial_eq_words hell source
      · have hcount : rawFiniteSourceRelationTableTransitionCount
            (ell := ell) (k := k) source = 3 := by
          simp [rawFiniteSourceRelationTableTransitionCount, hcard, hthin,
            hdegree]
        rw [hcount]
        simp [rawFiniteSourceRelationTableRun,
          rawFiniteSourceRelationTableStep,
          rawFiniteSourceRelationTableInitial, hcard, hthin, hdegree]
    · have hcount : rawFiniteSourceRelationTableTransitionCount
          (ell := ell) (k := k) source = 2 := by
        simp [rawFiniteSourceRelationTableTransitionCount, hcard, hthin]
      rw [hcount]
      simp [rawFiniteSourceRelationTableRun,
        rawFiniteSourceRelationTableStep,
        rawFiniteSourceRelationTableInitial, hcard, hthin]
  · simp [rawFiniteSourceRelationTableTransitionCount,
      rawFiniteSourceRelationTableRun,
      rawFiniteSourceRelationTableStep,
      rawFiniteSourceRelationTableInitial, hcard]

end
end UniqueGames.KMS.ComputationalEncoding
