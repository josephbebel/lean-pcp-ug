import UniqueGames.KMS.Raw.Machine

/-!
# KMS: the slot wire and its loading machine

In the polynomial-time form of the Khot–Minzer–Safra reduction, one candidate-pair slot is
presented to a machine as a single Boolean word, the *slot wire* `rawRelationSlotWireInput`: the
`m * (n + 1)` source bits of the 3Lin instance, the header and local characteristic table of the
left candidate, the same for the right candidate, and the two cube labels, in that order. The
semantic evaluator of a slot takes proofs of source validity as arguments and so is not a
finite-control machine. This file gives the first step of a finite-control evaluation: loading
the wire.

`rawRelationSlotWireMachine` is a Turing machine that reads the wire left to right into a finite
buffer, one cell per step. `rawRelationSlotWireMachine_run_input` shows that after
`rawRelationSlotWireLength n m ell k + 1` steps it halts with the whole wire in its buffer. Its
states are bounded bit buffers and carry no proof about the source.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open PCP.BGHSV05

/-- Length of the slot wire: `m * (n + 1)` source bits, then for each candidate `m` header bits
and `2 ^ (3 * k)` local-table bits, then two cube labels of `2 ^ ell` bits each. -/
def rawRelationSlotWireLength (n m ell k : ℕ) : ℕ :=
  m * (n + 1) + m + 2 ^ (3 * k) + m + 2 ^ (3 * k) + 2 ^ ell + 2 ^ ell

/-- The slot wire of `slot` over the source bits `source`: source bits, left header, left local
table, right header, right local table, left cube, right cube, concatenated. -/
def rawRelationSlotWireInput
    {n m ell k : ℕ} (source : Fin (m * (n + 1)) → Bool)
    (slot : RawCandidatePairScanSlot m ell k) : List Bool :=
  List.ofFn source ++
    List.ofFn slot.leftCandidate.1 ++
    List.ofFn slot.leftCandidate.2 ++
    List.ofFn slot.rightCandidate.1 ++
    List.ofFn slot.rightCandidate.2 ++
    List.ofFn slot.leftCube ++
    List.ofFn slot.rightCube

theorem rawRelationSlotWireInput_length
    {n m ell k : ℕ} (source : Fin (m * (n + 1)) → Bool)
    (slot : RawCandidatePairScanSlot m ell k) :
    (rawRelationSlotWireInput source slot).length = rawRelationSlotWireLength n m ell k := by
  simp [rawRelationSlotWireInput, rawRelationSlotWireLength, LocalSubspaceBitString]
  ring

/-- States of the wire-loading machine: `read index bits` has copied the first `index` cells of
the wire into `bits`, and `halted bits` holds the complete wire. -/
inductive RawRelationSlotWireState (n m ell k : ℕ) where
  | read (index : Fin (rawRelationSlotWireLength n m ell k + 1))
      (bits : Fin (rawRelationSlotWireLength n m ell k) → Bool)
  | halted (bits : Fin (rawRelationSlotWireLength n m ell k) → Bool)
  deriving DecidableEq, Fintype

/-- The wire-loading Turing machine. In state `read index bits` with `index` below the wire length
it stores the scanned cell at position `index` of the buffer, leaves the cell unchanged and moves
right; at `index` equal to the length it halts without moving. Halted states are fixed. -/
def rawRelationSlotWireMachine {n m ell k : ℕ} :
    TuringMachine Bool (RawRelationSlotWireState n m ell k) :=
  { δ := fun state cell =>
      match state with
      | .read index bits =>
          if h : index.val < rawRelationSlotWireLength n m ell k then
            (.read ⟨index.val + 1, by omega⟩
              (Function.update bits ⟨index.val, h⟩ cell), cell, .right)
          else
            (.halted bits, cell, .stay)
      | .halted bits => (.halted bits, cell, .stay) }

/-- Initial state of the wire-loading machine: cursor `0` and an all-`false` buffer. -/
def rawRelationSlotWireInitial {n m ell k : ℕ} :
    RawRelationSlotWireState n m ell k :=
  .read ⟨0, by omega⟩ (fun _ => false)

theorem rawRelationSlotWireMachine_step_read
    {n m ell k : ℕ}
    (index : Fin (rawRelationSlotWireLength n m ell k + 1))
    (hindex : index.val < rawRelationSlotWireLength n m ell k)
    (bits : Fin (rawRelationSlotWireLength n m ell k) → Bool)
    (head : ℕ) (tape : ℕ → Bool) :
    TapeConfig.step (rawRelationSlotWireMachine (n := n) (m := m) (ell := ell) (k := k))
        { tape := tape, head := head, state := .read index bits } =
      { tape := tape, head := head + 1,
        state := .read ⟨index.val + 1, by omega⟩
          (Function.update bits ⟨index.val, hindex⟩ (tape head)) } := by
  simp [TapeConfig.step, rawRelationSlotWireMachine, hindex, TapeConfig.move]

theorem rawRelationSlotWireMachine_step_terminal
    {n m ell k : ℕ}
    (bits : Fin (rawRelationSlotWireLength n m ell k) → Bool)
    (head : ℕ) (tape : ℕ → Bool) :
    TapeConfig.step (rawRelationSlotWireMachine (n := n) (m := m) (ell := ell) (k := k))
        { tape := tape, head := head,
          state := .read ⟨rawRelationSlotWireLength n m ell k, by omega⟩ bits } =
      { tape := tape, head := head,
        state := .halted bits } := by
  simp [TapeConfig.step, rawRelationSlotWireMachine, TapeConfig.move]

/-- The first `filled` cells of `w` as a buffer of length `L`, padded with `false`. -/
def rawRelationSlotWirePrefix {L : ℕ} (w : List Bool) (filled : ℕ) : Fin L → Bool :=
  fun i => if i.val < filled then w.getD i.val false else false

theorem rawRelationSlotWirePrefix_succ
    {L : ℕ} (w : List Bool) (filled : ℕ) (hfilled : filled < L) :
    Function.update (rawRelationSlotWirePrefix w filled) ⟨filled, hfilled⟩
        (w.getD filled false) = rawRelationSlotWirePrefix w (filled + 1) := by
  funext i
  by_cases hi : i.val = filled
  · have hi' : i = ⟨filled, hfilled⟩ := Fin.ext hi
    subst i
    simp [rawRelationSlotWirePrefix]
  · by_cases hlt : i.val < filled
    · have hne : i ≠ ⟨filled, hfilled⟩ := by
        intro h
        apply hi
        simpa using congrArg Fin.val h
      have hlt' : i.val < filled + 1 := by omega
      simp [rawRelationSlotWirePrefix, Function.update, hne, hlt, hlt']
    · have hlt' : ¬ i.val < filled + 1 := by omega
      have hne : i ≠ ⟨filled, hfilled⟩ := by
        intro h
        apply hi
        simpa using congrArg Fin.val h
      simp [rawRelationSlotWirePrefix, Function.update, hne, hlt, hlt']

theorem rawRelationSlotWireMachine_run_read
    {n m ell k : ℕ}
    (w : List Bool) (cursor : Fin (rawRelationSlotWireLength n m ell k + 1))
    (steps : ℕ) (hsteps : cursor.val + steps ≤ rawRelationSlotWireLength n m ell k)
    (bits : Fin (rawRelationSlotWireLength n m ell k) → Bool)
    (hbits : bits = rawRelationSlotWirePrefix w cursor.val)
    (head : ℕ) (tape : ℕ → Bool)
    (htape : ∀ i, tape (head + i) = w.getD (cursor.val + i) false) :
    TapeConfig.run (rawRelationSlotWireMachine (n := n) (m := m) (ell := ell) (k := k)) steps
        { tape := tape, head := head, state := .read cursor bits } =
      { tape := tape, head := head + steps,
        state := .read ⟨cursor.val + steps, by omega⟩
          (rawRelationSlotWirePrefix w (cursor.val + steps)) } := by
  induction steps generalizing cursor bits head with
  | zero => simp [hbits]
  | succ steps ih =>
      have hcursor : cursor.val < rawRelationSlotWireLength n m ell k := by omega
      have hstep := rawRelationSlotWireMachine_step_read
        (n := n) (m := m) (ell := ell) (k := k) cursor hcursor bits head tape
      rw [TapeConfig.run_succ, hstep]
      have hbits' :
          Function.update bits ⟨cursor.val, hcursor⟩ (tape head) =
            rawRelationSlotWirePrefix w (cursor.val + 1) := by
        have hzero : tape head = w.getD cursor.val false := by
          simpa using htape 0
        rw [hbits, hzero]
        simpa using rawRelationSlotWirePrefix_succ w cursor.val hcursor
      have hsteps' : (cursor.val + 1) + steps ≤ rawRelationSlotWireLength n m ell k := by
        omega
      have htape' : ∀ i, tape (head + 1 + i) =
          w.getD ((cursor.val + 1) + i) false := by
        intro i
        have h := htape (1 + i)
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h
      have hrest := ih (cursor := ⟨cursor.val + 1, by omega⟩)
        (bits := Function.update bits ⟨cursor.val, hcursor⟩ (tape head))
        (head := head + 1) hsteps' hbits' htape'
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrest

/-- Started on the slot wire of `source` and `slot` with the head at cell `0`, the wire-loading
machine halts after `rawRelationSlotWireLength n m ell k + 1` steps, with the tape unchanged, the
head at the end of the wire, and the whole wire in its buffer. -/
theorem rawRelationSlotWireMachine_run_input
    {n m ell k : ℕ}
    (source : Fin (m * (n + 1)) → Bool)
    (slot : RawCandidatePairScanSlot m ell k) :
    TapeConfig.run (rawRelationSlotWireMachine (n := n) (m := m) (ell := ell) (k := k))
        (rawRelationSlotWireLength n m ell k + 1)
        (TapeConfig.loadWord false
          (rawRelationSlotWireInitial (n := n) (m := m) (ell := ell) (k := k) :
            RawRelationSlotWireState n m ell k)
          (rawRelationSlotWireInput source slot)) =
      { tape := (TapeConfig.loadWord false
          (rawRelationSlotWireInitial (n := n) (m := m) (ell := ell) (k := k) :
            RawRelationSlotWireState n m ell k)
          (rawRelationSlotWireInput source slot)).tape,
        head := rawRelationSlotWireLength n m ell k,
        state := RawRelationSlotWireState.halted (n := n) (m := m) (ell := ell) (k := k)
          (fun i => (rawRelationSlotWireInput source slot).getD i.val false) } := by
  let w := rawRelationSlotWireInput source slot
  have hw : w.length = rawRelationSlotWireLength n m ell k := by
    exact rawRelationSlotWireInput_length source slot
  have hread := rawRelationSlotWireMachine_run_read
    (n := n) (m := m) (ell := ell) (k := k)
    w (cursor := (⟨0, by omega⟩ :
      Fin (rawRelationSlotWireLength n m ell k + 1)))
      (steps := rawRelationSlotWireLength n m ell k)
    (by simp) (bits := rawRelationSlotWirePrefix w 0)
    (by funext i; simp [rawRelationSlotWirePrefix]) 0
    (TapeConfig.loadWord false
      (rawRelationSlotWireInitial (n := n) (m := m) (ell := ell) (k := k) :
        RawRelationSlotWireState n m ell k) w).tape
    (by intro i; simp [TapeConfig.loadWord, w])
  have hq :
      (rawRelationSlotWireInitial (n := n) (m := m) (ell := ell) (k := k) :
          RawRelationSlotWireState n m ell k) =
        RawRelationSlotWireState.read (n := n) (m := m) (ell := ell) (k := k)
          ⟨0, by omega⟩ (rawRelationSlotWirePrefix w 0) := by
    change RawRelationSlotWireState.read (n := n) (m := m) (ell := ell) (k := k)
        ⟨0, by omega⟩ (fun _ => false) =
      RawRelationSlotWireState.read (n := n) (m := m) (ell := ell) (k := k)
        ⟨0, by omega⟩ (rawRelationSlotWirePrefix w 0)
    exact congrArg
      (fun bits : Fin (rawRelationSlotWireLength n m ell k) → Bool =>
        RawRelationSlotWireState.read (n := n) (m := m) (ell := ell) (k := k)
          ⟨0, by omega⟩ bits) (by
      funext i
      simp [rawRelationSlotWirePrefix])
  have hinitial := congrArg
    (fun q : RawRelationSlotWireState n m ell k =>
      TapeConfig.loadWord false q (rawRelationSlotWireInput source slot)) hq
  rw [hq] at hread
  have hread' :
      TapeConfig.run
          (rawRelationSlotWireMachine (n := n) (m := m) (ell := ell) (k := k))
          (rawRelationSlotWireLength n m ell k)
          { tape := (TapeConfig.loadWord false
              (RawRelationSlotWireState.read (n := n) (m := m) (ell := ell) (k := k)
                ⟨0, by omega⟩ (rawRelationSlotWirePrefix w 0)) w).tape,
            head := 0,
            state := RawRelationSlotWireState.read (n := n) (m := m) (ell := ell) (k := k)
              ⟨0, by omega⟩ (rawRelationSlotWirePrefix w 0) } =
        { tape := (TapeConfig.loadWord false
              (RawRelationSlotWireState.read (n := n) (m := m) (ell := ell) (k := k)
                ⟨0, by omega⟩ (rawRelationSlotWirePrefix w 0)) w).tape,
          head := rawRelationSlotWireLength n m ell k,
          state := RawRelationSlotWireState.read (n := n) (m := m) (ell := ell) (k := k)
            ⟨rawRelationSlotWireLength n m ell k, by omega⟩
            (rawRelationSlotWirePrefix w (rawRelationSlotWireLength n m ell k)) } := by
    simpa using hread
  rw [hinitial]
  change TapeConfig.run
      (rawRelationSlotWireMachine (n := n) (m := m) (ell := ell) (k := k))
      (rawRelationSlotWireLength n m ell k + 1)
      (TapeConfig.loadWord false
        (RawRelationSlotWireState.read (n := n) (m := m) (ell := ell) (k := k)
          ⟨0, by omega⟩ (rawRelationSlotWirePrefix w 0)) w) =
    { tape := (TapeConfig.loadWord false
        (RawRelationSlotWireState.read (n := n) (m := m) (ell := ell) (k := k)
          ⟨0, by omega⟩ (rawRelationSlotWirePrefix w 0)) w).tape,
      head := rawRelationSlotWireLength n m ell k,
      state := RawRelationSlotWireState.halted (n := n) (m := m) (ell := ell) (k := k)
        (fun i => w.getD i.val false) }
  rw [TapeConfig.run_add]
  have hconfig :
      TapeConfig.run
          (rawRelationSlotWireMachine (n := n) (m := m) (ell := ell) (k := k))
          (rawRelationSlotWireLength n m ell k)
          (TapeConfig.loadWord false
            (RawRelationSlotWireState.read (n := n) (m := m) (ell := ell) (k := k)
              ⟨0, by omega⟩ (rawRelationSlotWirePrefix w 0)) w) =
        TapeConfig.run
          (rawRelationSlotWireMachine (n := n) (m := m) (ell := ell) (k := k))
          (rawRelationSlotWireLength n m ell k)
          { tape := (TapeConfig.loadWord false
              (RawRelationSlotWireState.read (n := n) (m := m) (ell := ell) (k := k)
                ⟨0, by omega⟩ (rawRelationSlotWirePrefix w 0)) w).tape,
            head := 0,
            state := RawRelationSlotWireState.read (n := n) (m := m) (ell := ell) (k := k)
              ⟨0, by omega⟩ (rawRelationSlotWirePrefix w 0) } := by
    rfl
  rw [hconfig, hread']
  have hprefix :
      rawRelationSlotWirePrefix (L := rawRelationSlotWireLength n m ell k) w
          (rawRelationSlotWireLength n m ell k) =
        (fun i : Fin (rawRelationSlotWireLength n m ell k) => w.getD i.val false) := by
    funext i
    simp [rawRelationSlotWirePrefix, hw, i.isLt]
  rw [hprefix]
  simp [TapeConfig.step, rawRelationSlotWireMachine, TapeConfig.move, hw, w]

end ComputationalEncoding
end UniqueGames.KMS
