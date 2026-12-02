import UniqueGames.KMS.Raw.Slot.Runtime
import UniqueGames.KMS.Raw.RelationTableCarrier

/-!
# UniqueGames.KMS: proof-free raw runtime carrier

This leaf runs the validated raw candidate-pair slot evaluator over the complete ordered slot
carrier.  The outer control retains only a bounded cursor and a fixed-width raw-word `Finset`;
the source-derived wire buffers remain an external carrier.  The terminal theorem identifies the
result with the raw scan stream after duplicate elimination.

The endpoint is intentionally raw-coordinate data.  It does not identify raw words pointwise with
canonical semantic words: those encodings have different coordinate systems, and their aggregate
transport is a separate boundary.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open ExecutableSourceEncoding
open UniqueGames.KMS.ExecutableCandidateEnumeration
open PCP.BGHSV05

noncomputable section

inductive RawRuntimeRelationTableState (N n m ell k : ℕ) where
  | running (cursor : Fin (N + 1))
      (emitted : Finset (RawRelationSlotRuntimeWord m ell k)) :
      RawRuntimeRelationTableState N n m ell k
  | halted (table : Finset (RawRelationSlotRuntimeWord m ell k)) :
      RawRuntimeRelationTableState N n m ell k
  deriving DecidableEq, Fintype

noncomputable def rawRuntimeRelationTableStep
    {N n m ell k : ℕ}
    (hell : 1 ≤ ell)
    (buffers : Fin N → RawRelationSlotWireBuffer n m ell k) :
    RawRuntimeRelationTableState N n m ell k →
      RawRuntimeRelationTableState N n m ell k
  | .running cursor emitted =>
      if hcursor : cursor.val < N then
        let slot : Fin N := ⟨cursor.val, hcursor⟩
        let next : Fin (N + 1) := ⟨cursor.val + 1, by omega⟩
        match rawRelationSlotRuntimeRawWord? (buffers slot) with
        | none => .running next emitted
        | some word => .running next (insert word emitted)
      else
        .halted emitted
  | .halted table => .halted table

noncomputable def rawRuntimeRelationTableRun
    {N n m ell k : ℕ}
    (hell : 1 ≤ ell)
    (buffers : Fin N → RawRelationSlotWireBuffer n m ell k) :
    ℕ → RawRuntimeRelationTableState N n m ell k →
      RawRuntimeRelationTableState N n m ell k
  | 0, state => state
  | steps + 1, state =>
      rawRuntimeRelationTableRun hell buffers steps
        (rawRuntimeRelationTableStep hell buffers state)

noncomputable def rawRuntimeRelationTableInitial
    {N n m ell k : ℕ}
    (hell : 1 ≤ ell)
    (buffers : Fin N → RawRelationSlotWireBuffer n m ell k) :
    RawRuntimeRelationTableState N n m ell k :=
  .running ⟨0, by omega⟩ ∅

noncomputable def rawRuntimeRelationTableSegment
    {N n m ell k : ℕ}
    (hell : 1 ≤ ell)
    (buffers : Fin N → RawRelationSlotWireBuffer n m ell k)
    (cursor : Fin (N + 1))
    (steps : ℕ)
    (hsteps : cursor.val + steps ≤ N) :
    Finset (RawRelationSlotRuntimeWord m ell k) :=
  (List.ofFn (fun j : Fin steps =>
    rawRelationSlotRuntimeRawWord?
      (buffers ⟨cursor.val + j.val, by omega⟩))).filterMap id |>.toFinset

theorem rawRuntimeRelationTableSegment_succ
    {N n m ell k : ℕ}
    (hell : 1 ≤ ell)
    (buffers : Fin N → RawRelationSlotWireBuffer n m ell k)
    (cursor : Fin (N + 1))
    (steps : ℕ)
    (hsteps : cursor.val + (steps + 1) ≤ N) :
    rawRuntimeRelationTableSegment (N := N) (n := n) (m := m) (ell := ell) (k := k)
        hell buffers cursor (steps + 1) hsteps =
      match rawRelationSlotRuntimeRawWord? (buffers ⟨cursor.val, by omega⟩) with
      | none =>
          let next : Fin (N + 1) := ⟨cursor.val + 1, by omega⟩
          rawRuntimeRelationTableSegment (N := N) (n := n) (m := m) (ell := ell) (k := k)
            hell buffers next steps (by
            change cursor.val + 1 + steps ≤ N
            omega)
      | some word =>
          let next : Fin (N + 1) := ⟨cursor.val + 1, by omega⟩
          insert word (rawRuntimeRelationTableSegment
            (N := N) (n := n) (m := m) (ell := ell) (k := k)
            hell buffers next steps (by
            change cursor.val + 1 + steps ≤ N
            omega)) := by
  unfold rawRuntimeRelationTableSegment
  have hlist :
      List.ofFn (fun j : Fin (steps + 1) =>
        rawRelationSlotRuntimeRawWord?
          (buffers ⟨cursor.val + j.val, by omega⟩)) =
        rawRelationSlotRuntimeRawWord?
            (buffers ⟨cursor.val, by omega⟩) ::
          List.ofFn (fun j : Fin steps =>
            rawRelationSlotRuntimeRawWord?
              (buffers ⟨cursor.val + 1 + j.val, by omega⟩)) := by
    rw [← List.ofFn_cons]
    apply congrArg List.ofFn
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · rfl
    · congr 2
      apply Fin.ext
      simp
      omega
  rw [hlist]
  cases hword : rawRelationSlotRuntimeRawWord?
      (buffers ⟨cursor.val, by omega⟩) with
  | none =>
      simp only [hword, List.filterMap_cons]
      simp [id]
  | some word =>
      simp only [hword, List.filterMap_cons]
      simp [id]

theorem rawRuntimeRelationTableRun_running_segment
    {N n m ell k : ℕ}
    (hell : 1 ≤ ell)
    (buffers : Fin N → RawRelationSlotWireBuffer n m ell k)
    (cursor : Fin (N + 1))
    (steps : ℕ)
    (hsteps : cursor.val + steps ≤ N)
    (emitted : Finset (RawRelationSlotRuntimeWord m ell k)) :
    rawRuntimeRelationTableRun hell buffers steps (.running cursor emitted) =
      .running ⟨cursor.val + steps, by omega⟩
        (emitted ∪ rawRuntimeRelationTableSegment
          (N := N) (n := n) (m := m) (ell := ell) (k := k)
          hell buffers cursor steps hsteps) := by
  induction steps generalizing cursor emitted with
  | zero =>
      simp [rawRuntimeRelationTableRun, rawRuntimeRelationTableSegment, id]
  | succ steps ih =>
      have hcursor : cursor.val < N := by omega
      have hnext : cursor.val + 1 + steps ≤ N := by omega
      have hrun := ih (cursor := ⟨cursor.val + 1, by omega⟩)
        (hsteps := hnext) (emitted := emitted)
      rw [rawRuntimeRelationTableRun]
      simp only [rawRuntimeRelationTableStep, dite_eq_left hcursor]
      cases hword : rawRelationSlotRuntimeRawWord?
          (buffers ⟨cursor.val, hcursor⟩) with
      | none =>
          rw [rawRuntimeRelationTableSegment_succ
            (N := N) (n := n) (m := m) (ell := ell) (k := k)
            hell buffers cursor steps hsteps]
          simp only [hword]
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrun
      | some word =>
          rw [rawRuntimeRelationTableSegment_succ
            (N := N) (n := n) (m := m) (ell := ell) (k := k)
            hell buffers cursor steps hsteps]
          simp only [hword]
          simpa [Finset.insert_union, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
            (ih (cursor := ⟨cursor.val + 1, by omega⟩)
              (hsteps := hnext) (emitted := insert word emitted))

theorem rawRuntimeRelationTableRun_add
    {N n m ell k : ℕ}
    (hell : 1 ≤ ell)
    (buffers : Fin N → RawRelationSlotWireBuffer n m ell k)
    (a b : ℕ)
    (state : RawRuntimeRelationTableState N n m ell k) :
    rawRuntimeRelationTableRun hell buffers (a + b) state =
      rawRuntimeRelationTableRun hell buffers b
        (rawRuntimeRelationTableRun hell buffers a state) := by
  induction a generalizing state with
  | zero => simp [rawRuntimeRelationTableRun]
  | succ a ih =>
      simpa [Nat.succ_add, rawRuntimeRelationTableRun] using
        ih (state := rawRuntimeRelationTableStep hell buffers state)

theorem rawRuntimeRelationTableRun_initial_eq_segment
    {N n m ell k : ℕ}
    (hell : 1 ≤ ell)
    (buffers : Fin N → RawRelationSlotWireBuffer n m ell k) :
    rawRuntimeRelationTableRun (N := N) (n := n) (m := m) (ell := ell) (k := k)
        hell buffers (N + 1)
        (rawRuntimeRelationTableInitial (N := N) (n := n) (m := m) (ell := ell) (k := k)
          hell buffers) =
      .halted (rawRuntimeRelationTableSegment
        (N := N) (n := n) (m := m) (ell := ell) (k := k) hell buffers
        (0 : Fin (N + 1)) N (by simp)) := by
  change rawRuntimeRelationTableRun hell buffers (N + 1)
      (.running (0 : Fin (N + 1)) ∅) = _
  rw [rawRuntimeRelationTableRun_add hell buffers N 1]
  have hseg := rawRuntimeRelationTableRun_running_segment
    (N := N) (n := n) (m := m) (ell := ell) (k := k)
    hell buffers (0 : Fin (N + 1)) N (by simp) ∅
  rw [hseg]
  simp [rawRuntimeRelationTableRun, rawRuntimeRelationTableStep, id]

theorem rawRuntimeRelationTableSegment_buffersAt_eq_rawSlotWords_toFinset
    {n m ell k : ℕ}
    (hell : 1 ≤ ell)
    (source : Fin (m * (n + 1)) → Bool)
    (slots : List (RawCandidatePairScanSlot m ell k)) :
    rawRuntimeRelationTableSegment
        (N := (rawRelationSlotWireBuffers source slots).length)
        (n := n) (m := m) (ell := ell) (k := k)
        hell (rawRelationSlotWireBuffersAt source slots)
        (0 : Fin ((rawRelationSlotWireBuffers source slots).length + 1))
        (rawRelationSlotWireBuffers source slots).length (by simp) =
      ((rawRelationSlotWireBuffers source slots).filterMap
        (rawRelationSlotRuntimeRawWord?)).toFinset := by
  unfold rawRuntimeRelationTableSegment
  simp only [Fin.val_zero, Nat.zero_add]
  have hfilter : ∀ (L : ℕ)
      (g : Fin L → RawRelationSlotWireBuffer n m ell k),
      (List.ofFn (fun i => rawRelationSlotRuntimeRawWord? (g i))).filterMap id =
        (List.ofFn g).filterMap (rawRelationSlotRuntimeRawWord?) := by
    intro L g
    induction L with
    | zero => simp
    | succ L ih =>
        rw [List.ofFn_succ, List.ofFn_succ]
        cases h : rawRelationSlotRuntimeRawWord? (g 0) with
        | none =>
            simp [h]
            exact ih (fun i => g i.succ)
        | some word =>
            simp [h]
            exact ih (fun i => g i.succ)
  rw [hfilter]
  rw [rawRelationSlotWireBuffersAt_ofFn]

theorem rawRuntimeSlotWords_filterMap_eq_rawScan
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
    slots.filterMap (fun slot =>
      rawRelationSlotRuntimeRawWord? (n := n) (m := m) (ell := ell) (k := k)
        (rawRelationSlotWireDecode
          (n := n) (m := m) (ell := ell) (k := k)
          (fun i => (rawRelationSlotWireInput
            (n := n) (m := m) (ell := ell) (k := k) source slot).getD i.val false))) =
      rawCandidatePairWordsFromRawScan? (k := k) (ell := ell) T := by
  dsimp only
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
  let runtimeWord : RawCandidatePairScanSlot m ell k →
      Option (RawRelationSlotRuntimeWord m ell k) := fun slot =>
    rawRelationSlotRuntimeRawWord? (n := n) (m := m) (ell := ell) (k := k)
      (rawRelationSlotWireDecode
        (n := n) (m := m) (ell := ell) (k := k)
        (fun i => (rawRelationSlotWireInput
          (n := n) (m := m) (ell := ell) (k := k) source slot).getD i.val false))
  let scanWord : RawCandidatePairScanSlot m ell k →
      Option (RawRelationSlotRuntimeWord m ell k) := fun slot =>
    rawCandidatePairWordFromRawScan? (k := k) (ell := ell) T
      slot.leftCandidate slot.rightCandidate slot.leftCube slot.rightCube
  have hslot : ∀ slot, runtimeWord slot = scanWord slot := by
    intro slot
    simpa [runtimeWord, scanWord] using
      (rawRelationSlotRuntimeRawWord?_eq_rawScan_of_valid_source source slot
        hcardMachine hthinPhysical hdegreePhysical)
  have hmap : ∀ xs : List (RawCandidatePairScanSlot m ell k),
      xs.filterMap runtimeWord = xs.filterMap scanWord := by
    intro xs
    induction xs with
    | nil => rfl
    | cons slot xs ih =>
        cases hword : runtimeWord slot with
        | none =>
            have hscan : scanWord slot = none := by
              rw [← hslot slot, hword]
            simp [hword, hscan, ih]
        | some word =>
            have hscan : scanWord slot = some word := by
              rw [← hslot slot, hword]
            simp [hword, hscan, ih]
  calc
    slots.filterMap runtimeWord = slots.filterMap scanWord := hmap slots
    _ = rawCandidatePairWordsFromRawScan? (ell := ell) T := by
      dsimp [slots, scanWord]
      simp only [rawCandidatePairScanSlots, rawCandidatePairWordsFromRawScan?,
        List.filterMap_flatMap, List.filterMap_map]
      rfl

theorem rawRuntimeRelationTableRun_initial_eq_rawScan_toFinset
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
    rawRuntimeRelationTableRun hell
        (rawRelationSlotWireBuffersAt source slots)
        ((rawRelationSlotWireBuffers source slots).length + 1)
        (rawRuntimeRelationTableInitial hell
          (rawRelationSlotWireBuffersAt source slots)) =
      .halted (rawCandidatePairWordsFromRawScan? (k := k) (ell := ell) T).toFinset := by
  dsimp only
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
  rw [rawRuntimeRelationTableRun_initial_eq_segment]
  rw [rawRuntimeRelationTableSegment_buffersAt_eq_rawSlotWords_toFinset
    (n := n) (m := m) (ell := ell) (k := k) hell source slots]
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
  rw [hbuffers]
  rw [hsource]

end
end ComputationalEncoding
end UniqueGames.KMS
