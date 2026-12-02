import UniqueGames.KMS.Raw.Slot.Words

/-!
# KMS: scanning relation-slot buffers into a table of words

This file defines a state machine that scans a fixed array of relation-slot buffers
`buffers : Fin N → RawRelationSlotWireBuffer n m ell k`, evaluates `rawRelationSlotCanonicalWord?`
on each, and collects the words obtained in a `Finset`. The state holds only a cursor in
`0, …, N` and the collected set, so the state type is finite and carries no proofs about the
source. The main result, `rawFiniteRelationTableRun_initial_eq_canonicalWords_toFinset`, states
that after `N + 1` steps the machine halts with the set of words of
`rawRelationSlotCanonicalWords?` on the buffers, that is, the list `filterMap` with duplicates
removed. Each slot evaluation counts as one step; its own cost is not accounted for here.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open ExecutableSourceEncoding
open KMS.ExecutableCandidateEnumeration
open PCP.BGHSV05

noncomputable section

/-- A relation word: a Boolean word of width `localCharacteristicBLCOrderedPairBitWidthAt ell k m`,
the width of the encoding of an ordered pair of vertex–cube pairs. -/
abbrev RawFixedRelationWord (m ell k : ℕ) :=
  Fin (localCharacteristicBLCOrderedPairBitWidthAt ell k m) → Bool

/-- State of the slot scan: running with a cursor in `0, …, N` and the words emitted so far, or
halted with the final table. -/
inductive RawFiniteRelationTableState (N n m ell k : ℕ) where
  | running (cursor : Fin (N + 1))
      (emitted : Finset (RawFixedRelationWord m ell k)) :
      RawFiniteRelationTableState N n m ell k
  | halted (table : Finset (RawFixedRelationWord m ell k)) :
      RawFiniteRelationTableState N n m ell k
  deriving DecidableEq, Fintype

/-- One step of the slot scan: at a cursor `i < N`, insert the word of slot `i` (if it has one)
and advance; at `N`, halt with the words collected. -/
noncomputable def rawFiniteRelationTableStep
    {N n m ell k : ℕ}
    (buffers : Fin N → RawRelationSlotWireBuffer n m ell k) :
    RawFiniteRelationTableState N n m ell k →
      RawFiniteRelationTableState N n m ell k
  | .running cursor emitted =>
      if hcursor : cursor.val < N then
        let slot : Fin N := ⟨cursor.val, hcursor⟩
        let next : Fin (N + 1) := ⟨cursor.val + 1, by omega⟩
        match rawRelationSlotCanonicalWord? (buffers slot) with
        | none => .running next emitted
        | some word => .running next (insert word emitted)
      else
        .halted emitted
  | .halted table => .halted table

/-- `steps` iterations of `rawFiniteRelationTableStep`. -/
noncomputable def rawFiniteRelationTableRun
    {N n m ell k : ℕ}
    (hell : 1 ≤ ell)
    (buffers : Fin N → RawRelationSlotWireBuffer n m ell k) :
    ℕ → RawFiniteRelationTableState N n m ell k →
      RawFiniteRelationTableState N n m ell k
  | 0, state => state
  | steps + 1, state =>
      rawFiniteRelationTableRun (N := N) (n := n) (m := m) (ell := ell) (k := k)
        hell buffers steps
        (rawFiniteRelationTableStep (N := N) (n := n) (m := m) (ell := ell) (k := k) buffers state)

/-- The initial state: cursor `0` and no words. -/
noncomputable def rawFiniteRelationTableInitial
    {N n m ell k : ℕ} :
    RawFiniteRelationTableState N n m ell k :=
  .running ⟨0, by omega⟩ ∅

/-- The set of words produced by the `steps` slots starting at `cursor`. -/
noncomputable def rawFiniteRelationTableSegment
    {N n m ell k : ℕ}
    (buffers : Fin N → RawRelationSlotWireBuffer n m ell k)
    (cursor : Fin (N + 1))
    (steps : ℕ)
    (hsteps : cursor.val + steps ≤ N) :
    Finset (RawFixedRelationWord m ell k) :=
  (List.ofFn (fun j : Fin steps =>
    rawRelationSlotCanonicalWord?
      (buffers ⟨cursor.val + j.val, by omega⟩))).filterMap id |>.toFinset

theorem rawFiniteRelationTableSegment_succ
    {N n m ell k : ℕ}
    (buffers : Fin N → RawRelationSlotWireBuffer n m ell k)
    (cursor : Fin (N + 1))
    (steps : ℕ)
    (hsteps : cursor.val + (steps + 1) ≤ N) :
    rawFiniteRelationTableSegment (N := N) (n := n) (m := m) (ell := ell) (k := k) buffers cursor (steps + 1) hsteps =
      match rawRelationSlotCanonicalWord? (buffers ⟨cursor.val, by omega⟩) with
      | none =>
          let next : Fin (N + 1) := ⟨cursor.val + 1, by omega⟩
          rawFiniteRelationTableSegment (N := N) (n := n) (m := m) (ell := ell) (k := k) buffers next steps (by
            change cursor.val + 1 + steps ≤ N
            omega)
      | some word =>
          let next : Fin (N + 1) := ⟨cursor.val + 1, by omega⟩
          insert word (rawFiniteRelationTableSegment (N := N) (n := n) (m := m) (ell := ell) (k := k) buffers next steps (by
            change cursor.val + 1 + steps ≤ N
            omega)) := by
  unfold rawFiniteRelationTableSegment
  have hlist :
      List.ofFn (fun j : Fin (steps + 1) =>
        rawRelationSlotCanonicalWord?
          (buffers ⟨cursor.val + j.val, by omega⟩)) =
        rawRelationSlotCanonicalWord? (buffers ⟨cursor.val, by omega⟩) ::
          List.ofFn (fun j : Fin steps =>
            rawRelationSlotCanonicalWord?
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
  cases hword : rawRelationSlotCanonicalWord? (buffers ⟨cursor.val, by omega⟩) with
  | none =>
      simp only [List.filterMap_cons]
      simp [id]
  | some word =>
      simp only [List.filterMap_cons]
      simp [id]

theorem rawFiniteRelationTableRun_running_segment
    {N n m ell k : ℕ}
    (hell : 1 ≤ ell)
    (buffers : Fin N → RawRelationSlotWireBuffer n m ell k)
    (cursor : Fin (N + 1))
    (steps : ℕ)
    (hsteps : cursor.val + steps ≤ N)
    (emitted : Finset (RawFixedRelationWord m ell k)) :
    rawFiniteRelationTableRun hell buffers steps (.running cursor emitted) =
      .running ⟨cursor.val + steps, by omega⟩
        (emitted ∪ rawFiniteRelationTableSegment
          (N := N) (n := n) (m := m) (ell := ell) (k := k) buffers cursor steps hsteps) := by
  induction steps generalizing cursor emitted with
  | zero =>
      simp [rawFiniteRelationTableRun, rawFiniteRelationTableSegment, id]
  | succ steps ih =>
      have hcursor : cursor.val < N := by omega
      have hnext : cursor.val + 1 + steps ≤ N := by omega
      have hrun := ih (cursor := ⟨cursor.val + 1, by omega⟩)
        (hsteps := hnext) (emitted := emitted)
      rw [rawFiniteRelationTableRun]
      simp only [rawFiniteRelationTableStep, dite_eq_left hcursor]
      cases hword : rawRelationSlotCanonicalWord?
          (buffers ⟨cursor.val, hcursor⟩) with
      | none =>
          rw [rawFiniteRelationTableSegment_succ
            (N := N) (n := n) (m := m) (ell := ell) (k := k) buffers cursor steps hsteps]
          simp only [hword]
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrun
      | some word =>
          rw [rawFiniteRelationTableSegment_succ
            (N := N) (n := n) (m := m) (ell := ell) (k := k) buffers cursor steps hsteps]
          simp only [hword]
          simpa [Finset.insert_union, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
            (ih (cursor := ⟨cursor.val + 1, by omega⟩)
              (hsteps := hnext) (emitted := insert word emitted))

theorem rawFiniteRelationTableRun_add
    {N n m ell k : ℕ}
    (hell : 1 ≤ ell)
    (buffers : Fin N → RawRelationSlotWireBuffer n m ell k)
    (a b : ℕ)
    (state : RawFiniteRelationTableState N n m ell k) :
    rawFiniteRelationTableRun hell buffers (a + b) state =
      rawFiniteRelationTableRun hell buffers b
        (rawFiniteRelationTableRun hell buffers a state) := by
  induction a generalizing state with
  | zero => simp [rawFiniteRelationTableRun]
  | succ a ih =>
      simpa [Nat.succ_add, rawFiniteRelationTableRun] using
        ih (state := rawFiniteRelationTableStep buffers state)

theorem rawFiniteRelationTableRun_initial_eq_segment
    {N n m ell k : ℕ}
    (hell : 1 ≤ ell)
    (buffers : Fin N → RawRelationSlotWireBuffer n m ell k) :
    rawFiniteRelationTableRun (N := N) (n := n) (m := m) (ell := ell) (k := k)
        hell buffers (N + 1)
        (rawFiniteRelationTableInitial (N := N) (n := n) (m := m) (ell := ell) (k := k)) =
      .halted (rawFiniteRelationTableSegment
        (N := N) (n := n) (m := m) (ell := ell) (k := k) buffers
        (0 : Fin (N + 1)) N (by simp)) := by
  change rawFiniteRelationTableRun hell buffers (N + 1)
      (.running (0 : Fin (N + 1)) ∅) = _
  rw [rawFiniteRelationTableRun_add hell buffers N 1]
  have hseg := rawFiniteRelationTableRun_running_segment
    (N := N) (n := n) (m := m) (ell := ell) (k := k)
    hell buffers (0 : Fin (N + 1)) N (by simp) ∅
  rw [hseg]
  simp [rawFiniteRelationTableRun, rawFiniteRelationTableStep]

/-- The list `rawRelationSlotWireBuffers source slots` as a function on its indices. -/
noncomputable def rawRelationSlotWireBuffersAt
    {n m ell k : ℕ}
    (source : Fin (m * (n + 1)) → Bool)
    (slots : List (RawCandidatePairScanSlot m ell k)) :
    Fin ((rawRelationSlotWireBuffers source slots).length) →
      RawRelationSlotWireBuffer n m ell k :=
  fun i => (rawRelationSlotWireBuffers source slots).get i

theorem rawRelationSlotWireBuffersAt_ofFn
    {n m ell k : ℕ}
    (source : Fin (m * (n + 1)) → Bool)
    (slots : List (RawCandidatePairScanSlot m ell k)) :
    List.ofFn (rawRelationSlotWireBuffersAt source slots) =
      rawRelationSlotWireBuffers source slots := by
  change List.ofFn (List.get (rawRelationSlotWireBuffers source slots)) =
    rawRelationSlotWireBuffers source slots
  exact List.ofFn_get _

theorem rawFiniteRelationTableSegment_buffersAt_eq_canonicalWords_toFinset
    {n m ell k : ℕ}
    (source : Fin (m * (n + 1)) → Bool)
    (slots : List (RawCandidatePairScanSlot m ell k)) :
    rawFiniteRelationTableSegment
        (N := (rawRelationSlotWireBuffers source slots).length)
        (n := n) (m := m) (ell := ell) (k := k) (rawRelationSlotWireBuffersAt source slots)
        (0 : Fin ((rawRelationSlotWireBuffers source slots).length + 1))
        (rawRelationSlotWireBuffers source slots).length (by simp) =
      (rawRelationSlotCanonicalWords? (rawRelationSlotWireBuffers source slots)).toFinset := by
  unfold rawFiniteRelationTableSegment
  simp only [Fin.val_zero, Nat.zero_add]
  have hfilter : ∀ (L : ℕ)
      (g : Fin L → RawRelationSlotWireBuffer n m ell k),
      (List.ofFn (fun i => rawRelationSlotCanonicalWord? (g i))).filterMap id =
        (List.ofFn g).filterMap (rawRelationSlotCanonicalWord?) := by
    intro L g
    induction L with
    | zero => simp
    | succ L ih =>
        rw [List.ofFn_succ, List.ofFn_succ]
        cases h : rawRelationSlotCanonicalWord? (g 0) with
        | none =>
            simp [h]
            exact ih (fun i => g i.succ)
        | some word =>
            simp [h]
            exact ih (fun i => g i.succ)
  rw [hfilter]
  rw [rawRelationSlotWireBuffersAt_ofFn]
  rfl

/-- Scanning the slot buffers of `source` from the initial state halts after one step per buffer
plus one with the set of canonical words of the buffers. -/
theorem rawFiniteRelationTableRun_initial_eq_canonicalWords_toFinset
    {n m ell k : ℕ}
    (hell : 1 ≤ ell)
    (source : Fin (m * (n + 1)) → Bool)
    (slots : List (RawCandidatePairScanSlot m ell k)) :
    rawFiniteRelationTableRun hell (rawRelationSlotWireBuffersAt source slots)
        ((rawRelationSlotWireBuffers source slots).length + 1)
        (rawFiniteRelationTableInitial
          (N := (rawRelationSlotWireBuffers source slots).length)
          (n := n) (m := m) (ell := ell) (k := k)) =
      .halted (rawRelationSlotCanonicalWords? (rawRelationSlotWireBuffers source slots)).toFinset := by
  rw [rawFiniteRelationTableRun_initial_eq_segment]
  rw [rawFiniteRelationTableSegment_buffersAt_eq_canonicalWords_toFinset]

end
end UniqueGames.KMS.ComputationalEncoding
