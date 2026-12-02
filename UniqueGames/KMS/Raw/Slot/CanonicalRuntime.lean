import UniqueGames.KMS.Raw.Slot.Canonical
import UniqueGames.KMS.Raw.RelationTableCarrier

/-!
# KMS: relation-table scan with gated canonical slot words

This file is the counterpart of `UniqueGames.KMS.Raw.RelationTableCarrier` in which each slot is
evaluated by `rawRelationSlotRuntimeCanonicalWord?`: the raw slot runtime decides whether the slot
emits a word, and the emitted word is the canonical one. The state holds only a cursor and the
`Finset` of canonical words collected so far. The main result,
`rawCanonicalRuntimeRelationTableRun_initial_eq_canonicalWords`, states that on a source passing
the three source checks, the scan over the slot buffers of all candidate pairs
(`rawCandidatePairScanSlots`) halts after one step per buffer plus one with the set of words of
`rawRelationSlotCanonicalWords?`.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open ExecutableSourceEncoding
open KMS.ExecutableCandidateEnumeration
open PCP.BGHSV05

noncomputable section

/-- State of the slot scan: running with a cursor in `0, …, N` and the canonical words emitted so
far, or halted with the final table. -/
inductive RawCanonicalRuntimeRelationTableState (N n m ell k : ℕ) where
  | running (cursor : Fin (N + 1))
      (emitted : Finset (RawFixedRelationWord m ell k)) :
      RawCanonicalRuntimeRelationTableState N n m ell k
  | halted (table : Finset (RawFixedRelationWord m ell k)) :
      RawCanonicalRuntimeRelationTableState N n m ell k
  deriving DecidableEq, Fintype

/-- One step of the slot scan: at a cursor `i < N`, insert the gated canonical word of slot `i`
(if it has one) and advance; at `N`, halt with the words collected. -/
noncomputable def rawCanonicalRuntimeRelationTableStep
    {N n m ell k : ℕ}
    (buffers : Fin N → RawRelationSlotWireBuffer n m ell k) :
    RawCanonicalRuntimeRelationTableState N n m ell k →
      RawCanonicalRuntimeRelationTableState N n m ell k
  | .running cursor emitted =>
      if hcursor : cursor.val < N then
        let slot : Fin N := ⟨cursor.val, hcursor⟩
        let next : Fin (N + 1) := ⟨cursor.val + 1, by omega⟩
        match rawRelationSlotRuntimeCanonicalWord? (buffers slot) with
        | none => .running next emitted
        | some word => .running next (insert word emitted)
      else
        .halted emitted
  | .halted table => .halted table

/-- `steps` iterations of `rawCanonicalRuntimeRelationTableStep`. -/
noncomputable def rawCanonicalRuntimeRelationTableRun
    {N n m ell k : ℕ}
    (hell : 1 ≤ ell)
    (buffers : Fin N → RawRelationSlotWireBuffer n m ell k) :
    ℕ → RawCanonicalRuntimeRelationTableState N n m ell k →
      RawCanonicalRuntimeRelationTableState N n m ell k
  | 0, state => state
  | steps + 1, state =>
      rawCanonicalRuntimeRelationTableRun hell buffers steps
        (rawCanonicalRuntimeRelationTableStep buffers state)

/-- The initial state: cursor `0` and no words. -/
noncomputable def rawCanonicalRuntimeRelationTableInitial
    {N n m ell k : ℕ} :
    RawCanonicalRuntimeRelationTableState N n m ell k :=
  .running ⟨0, by omega⟩ ∅

/-- The set of gated canonical words produced by the `steps` slots starting at `cursor`. -/
noncomputable def rawCanonicalRuntimeRelationTableSegment
    {N n m ell k : ℕ}
    (buffers : Fin N → RawRelationSlotWireBuffer n m ell k)
    (cursor : Fin (N + 1))
    (steps : ℕ)
    (hsteps : cursor.val + steps ≤ N) :
    Finset (RawFixedRelationWord m ell k) :=
  (List.ofFn (fun j : Fin steps =>
    rawRelationSlotRuntimeCanonicalWord?
      (buffers ⟨cursor.val + j.val, by omega⟩))).filterMap id |>.toFinset

theorem rawCanonicalRuntimeRelationTableSegment_succ
    {N n m ell k : ℕ}
    (buffers : Fin N → RawRelationSlotWireBuffer n m ell k)
    (cursor : Fin (N + 1))
    (steps : ℕ)
    (hsteps : cursor.val + (steps + 1) ≤ N) :
    rawCanonicalRuntimeRelationTableSegment
        (N := N) (n := n) (m := m) (ell := ell) (k := k) buffers cursor (steps + 1) hsteps =
      match rawRelationSlotRuntimeCanonicalWord? (buffers ⟨cursor.val, by omega⟩) with
      | none =>
          let next : Fin (N + 1) := ⟨cursor.val + 1, by omega⟩
          rawCanonicalRuntimeRelationTableSegment
            (N := N) (n := n) (m := m) (ell := ell) (k := k) buffers next steps (by
            change cursor.val + 1 + steps ≤ N
            omega)
      | some word =>
          let next : Fin (N + 1) := ⟨cursor.val + 1, by omega⟩
          insert word (rawCanonicalRuntimeRelationTableSegment
            (N := N) (n := n) (m := m) (ell := ell) (k := k) buffers next steps (by
            change cursor.val + 1 + steps ≤ N
            omega)) := by
  unfold rawCanonicalRuntimeRelationTableSegment
  have hlist :
      List.ofFn (fun j : Fin (steps + 1) =>
        rawRelationSlotRuntimeCanonicalWord?
          (buffers ⟨cursor.val + j.val, by omega⟩)) =
        rawRelationSlotRuntimeCanonicalWord? (buffers ⟨cursor.val, by omega⟩) ::
          List.ofFn (fun j : Fin steps =>
            rawRelationSlotRuntimeCanonicalWord?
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
  cases hword : rawRelationSlotRuntimeCanonicalWord?
      (buffers ⟨cursor.val, by omega⟩) with
  | none =>
      simp only [List.filterMap_cons]
      simp [id]
  | some word =>
      simp only [List.filterMap_cons]
      simp [id]

theorem rawCanonicalRuntimeRelationTableRun_running_segment
    {N n m ell k : ℕ}
    (hell : 1 ≤ ell)
    (buffers : Fin N → RawRelationSlotWireBuffer n m ell k)
    (cursor : Fin (N + 1))
    (steps : ℕ)
    (hsteps : cursor.val + steps ≤ N)
    (emitted : Finset (RawFixedRelationWord m ell k)) :
    rawCanonicalRuntimeRelationTableRun hell buffers steps (.running cursor emitted) =
      .running ⟨cursor.val + steps, by omega⟩
        (emitted ∪ rawCanonicalRuntimeRelationTableSegment
          (N := N) (n := n) (m := m) (ell := ell) (k := k) buffers cursor steps hsteps) := by
  induction steps generalizing cursor emitted with
  | zero =>
      simp [rawCanonicalRuntimeRelationTableRun,
        rawCanonicalRuntimeRelationTableSegment, id]
  | succ steps ih =>
      have hcursor : cursor.val < N := by omega
      have hnext : cursor.val + 1 + steps ≤ N := by omega
      have hrun := ih (cursor := ⟨cursor.val + 1, by omega⟩)
        (hsteps := hnext) (emitted := emitted)
      rw [rawCanonicalRuntimeRelationTableRun]
      simp only [rawCanonicalRuntimeRelationTableStep, dite_eq_left hcursor]
      cases hword : rawRelationSlotRuntimeCanonicalWord?
          (buffers ⟨cursor.val, hcursor⟩) with
      | none =>
          rw [rawCanonicalRuntimeRelationTableSegment_succ
            (N := N) (n := n) (m := m) (ell := ell) (k := k) buffers cursor steps hsteps]
          simp only [hword]
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrun
      | some word =>
          rw [rawCanonicalRuntimeRelationTableSegment_succ
            (N := N) (n := n) (m := m) (ell := ell) (k := k) buffers cursor steps hsteps]
          simp only [hword]
          simpa [Finset.insert_union, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
            (ih (cursor := ⟨cursor.val + 1, by omega⟩)
              (hsteps := hnext) (emitted := insert word emitted))

theorem rawCanonicalRuntimeRelationTableRun_add
    {N n m ell k : ℕ}
    (hell : 1 ≤ ell)
    (buffers : Fin N → RawRelationSlotWireBuffer n m ell k)
    (a b : ℕ)
    (state : RawCanonicalRuntimeRelationTableState N n m ell k) :
    rawCanonicalRuntimeRelationTableRun hell buffers (a + b) state =
      rawCanonicalRuntimeRelationTableRun hell buffers b
        (rawCanonicalRuntimeRelationTableRun hell buffers a state) := by
  induction a generalizing state with
  | zero => simp [rawCanonicalRuntimeRelationTableRun]
  | succ a ih =>
      simpa [Nat.succ_add, rawCanonicalRuntimeRelationTableRun] using
        ih (state := rawCanonicalRuntimeRelationTableStep buffers state)

theorem rawCanonicalRuntimeRelationTableRun_initial_eq_segment
    {N n m ell k : ℕ}
    (hell : 1 ≤ ell)
    (buffers : Fin N → RawRelationSlotWireBuffer n m ell k) :
    rawCanonicalRuntimeRelationTableRun
        (N := N) (n := n) (m := m) (ell := ell) (k := k)
        hell buffers (N + 1)
        (rawCanonicalRuntimeRelationTableInitial
          (N := N) (n := n) (m := m) (ell := ell) (k := k)) =
      .halted (rawCanonicalRuntimeRelationTableSegment
        (N := N) (n := n) (m := m) (ell := ell) (k := k) buffers (0 : Fin (N + 1)) N (by simp)) := by
  change rawCanonicalRuntimeRelationTableRun hell buffers (N + 1)
      (.running (0 : Fin (N + 1)) ∅) = _
  rw [rawCanonicalRuntimeRelationTableRun_add hell buffers N 1]
  have hseg := rawCanonicalRuntimeRelationTableRun_running_segment
    (N := N) (n := n) (m := m) (ell := ell) (k := k)
    hell buffers (0 : Fin (N + 1)) N (by simp) ∅
  rw [hseg]
  simp [rawCanonicalRuntimeRelationTableRun,
    rawCanonicalRuntimeRelationTableStep]

theorem rawCanonicalRuntimeRelationTableSegment_buffersAt_eq_canonicalWords_toFinset
    {n m ell k : ℕ}
    (hell : 1 ≤ ell)
    (source : Fin (m * (n + 1)) → Bool)
    (slots : List (RawCandidatePairScanSlot m ell k))
    (hcardMachine : rawSourceRowsCardMachineValid? source = true)
    (hthinPhysical : rawSourceThinPhysical? source = true)
    (hdegreePhysical : rawSourceDegreePhysical? source = true) :
    rawCanonicalRuntimeRelationTableSegment
        (N := (rawRelationSlotWireBuffers source slots).length)
        (n := n) (m := m) (ell := ell) (k := k) (rawRelationSlotWireBuffersAt source slots)
        (0 : Fin ((rawRelationSlotWireBuffers source slots).length + 1))
        (rawRelationSlotWireBuffers source slots).length (by simp) =
      (rawRelationSlotCanonicalWords?
        (rawRelationSlotWireBuffers source slots)).toFinset := by
  unfold rawCanonicalRuntimeRelationTableSegment
  simp only [Fin.val_zero, Nat.zero_add]
  have hfilter : ∀ (L : ℕ)
      (g : Fin L → RawRelationSlotWireBuffer n m ell k),
      (List.ofFn (fun i => rawRelationSlotRuntimeCanonicalWord? (g i))).filterMap id =
        (List.ofFn g).filterMap (rawRelationSlotRuntimeCanonicalWord?) := by
    intro L g
    induction L with
    | zero => simp
    | succ L ih =>
        rw [List.ofFn_succ, List.ofFn_succ]
        cases h : rawRelationSlotRuntimeCanonicalWord? (g 0) with
        | none =>
            simp [h]
            exact ih (fun i => g i.succ)
        | some word =>
            simp [h]
            exact ih (fun i => g i.succ)
  rw [hfilter]
  rw [rawRelationSlotWireBuffersAt_ofFn]
  have hmap :
      (rawRelationSlotWireBuffers source slots).filterMap
          (rawRelationSlotRuntimeCanonicalWord?) =
        (rawRelationSlotWireBuffers source slots).filterMap
          (rawRelationSlotCanonicalWord?) := by
    induction slots with
    | nil => rfl
    | cons slot slots ih =>
        have hhead := rawRelationSlotRuntimeCanonicalWord?_wireInput_eq_canonical
          source slot hell hcardMachine hthinPhysical hdegreePhysical
        cases hword : rawRelationSlotRuntimeCanonicalWord?
            (rawRelationSlotWireDecode
              (fun i => (rawRelationSlotWireInput source slot).getD i.val false)) with
        | none =>
            have hcanonical :
                rawRelationSlotCanonicalWord? (n := n) (m := m) (ell := ell) (k := k)
                    (rawRelationSlotWireDecode (n := n) (m := m) (ell := ell) (k := k)
                      (fun i => (rawRelationSlotWireInput source slot).getD i.val false)) = none := by
              rw [← hhead, hword]
            simp only [rawRelationSlotWireBuffers, List.map_cons, List.filterMap_cons,
              hword, hcanonical]
            have htail := ih
            simpa only [rawRelationSlotWireBuffers] using htail
        | some word =>
            have hcanonical :
                rawRelationSlotCanonicalWord? (n := n) (m := m) (ell := ell) (k := k)
                    (rawRelationSlotWireDecode (n := n) (m := m) (ell := ell) (k := k)
                      (fun i => (rawRelationSlotWireInput source slot).getD i.val false)) = some word := by
              rw [← hhead, hword]
            simp only [rawRelationSlotWireBuffers, List.map_cons, List.filterMap_cons,
              hword, hcanonical]
            congr 1
  rw [hmap]
  rfl

/-- On a source passing the card, thinness and degree checks, scanning the slot buffers of all
candidate pairs of the decoded source table halts after one step per buffer plus one with the set
of canonical words `rawRelationSlotCanonicalWords?` of those buffers. -/
theorem rawCanonicalRuntimeRelationTableRun_initial_eq_canonicalWords
    {n m ell k : ℕ}
    (source : Fin (m * (n + 1)) → Bool)
    (hell : 1 ≤ ell)
    (hcardMachine : rawSourceRowsCardMachineValid? source = true)
    (hthinPhysical : rawSourceThinPhysical? source = true)
    (hdegreePhysical : rawSourceDegreePhysical? source = true) :
    let _ : ExecutableSourceEncoding.Raw.sourceCardValid? source = true :=
      (rawSourceRowsCardMachineValid?_iff source).1 hcardMachine
    let _ : ExecutableSourceEncoding.Raw.sourcePairwiseThin? source = true := by
      rw [← rawSourceThinIndexPairs_all_accept_physical_iff source]
      exact hthinPhysical
    let _ : ExecutableSourceEncoding.Raw.sourceDegreeFive? source = true :=
      (rawSourceDegreePhysical?_iff source).1 hdegreePhysical
    let T := ExecutableSourceEncoding.Raw.sourceTableDecode source
    let slots := rawCandidatePairScanSlots
      (n := n) (m := m) (ell := ell) (k := k) T
    rawCanonicalRuntimeRelationTableRun hell
        (rawRelationSlotWireBuffersAt source slots)
        ((rawRelationSlotWireBuffers source slots).length + 1)
        (rawCanonicalRuntimeRelationTableInitial
          (N := (rawRelationSlotWireBuffers source slots).length)
          (n := n) (m := m) (ell := ell) (k := k)) =
      .halted (rawRelationSlotCanonicalWords? (rawRelationSlotWireBuffers source slots)).toFinset := by
  dsimp only
  let T := ExecutableSourceEncoding.Raw.sourceTableDecode source
  let slots := rawCandidatePairScanSlots
    (n := n) (m := m) (ell := ell) (k := k) T
  rw [rawCanonicalRuntimeRelationTableRun_initial_eq_segment]
  rw [rawCanonicalRuntimeRelationTableSegment_buffersAt_eq_canonicalWords_toFinset
    hell source slots hcardMachine hthinPhysical hdegreePhysical]

end
end ComputationalEncoding
end UniqueGames.KMS
