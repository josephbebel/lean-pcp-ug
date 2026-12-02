import UniqueGames.KMS.Raw.Slot.Runtime
import UniqueGames.KMS.Raw.Slot.Wire

/-!
# UniqueGames.KMS: explicit wire-to-slot runtime composition

This leaf composes the bounded source/candidate/cube wire loader with the proof-free raw slot
runtime.  The loader retains the complete Boolean payload in a finite buffer, decodes only at the
terminal wire cursor, and then runs the finite constraint/cloud evaluator without placing source
validity proofs or semantic coordinate witnesses in machine control.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open PCP.BGHSV05

noncomputable section

inductive RawRelationSlotWireRuntimeState (n m ell k : ℕ) where
  | load (index : Fin (rawRelationSlotWireLength n m ell k + 1))
      (bits : Fin (rawRelationSlotWireLength n m ell k) → Bool) :
      RawRelationSlotWireRuntimeState n m ell k
  | evaluate (state : RawRelationSlotRuntimeState n m ell k) :
      RawRelationSlotWireRuntimeState n m ell k
  deriving DecidableEq, Fintype

def rawRelationSlotWireRuntimeMachine
    {n m ell k : ℕ} (hell : 1 ≤ ell) :
    TuringMachine Bool (RawRelationSlotWireRuntimeState n m ell k) :=
  { δ := fun state cell =>
      match state with
      | .load index bits =>
          if h : index.val < rawRelationSlotWireLength n m ell k then
            (.load ⟨index.val + 1, by omega⟩
              (Function.update bits ⟨index.val, h⟩ cell), cell, .right)
          else
            (.evaluate (rawRelationSlotRuntimeInitial (rawRelationSlotWireDecode bits)),
              cell, .stay)
      | .evaluate state =>
          (.evaluate (rawRelationSlotRuntimeStep state), cell, .stay) }

def rawRelationSlotWireRuntimeInitial {n m ell k : ℕ} :
    RawRelationSlotWireRuntimeState n m ell k :=
  .load ⟨0, by omega⟩ (fun _ => false)

theorem rawRelationSlotWireRuntimeMachine_run_load
    {n m ell k : ℕ} (hell : 1 ≤ ell)
    (w : List Bool) (cursor : Fin (rawRelationSlotWireLength n m ell k + 1))
    (steps : ℕ) (hsteps : cursor.val + steps ≤ rawRelationSlotWireLength n m ell k)
    (bits : Fin (rawRelationSlotWireLength n m ell k) → Bool)
    (hbits : bits = rawRelationSlotWirePrefix w cursor.val)
    (head : ℕ) (tape : ℕ → Bool)
    (htape : ∀ i, tape (head + i) = w.getD (cursor.val + i) false) :
    TapeConfig.run (rawRelationSlotWireRuntimeMachine hell) steps
        { tape := tape, head := head,
          state := .load cursor bits } =
      { tape := tape, head := head + steps,
        state := .load ⟨cursor.val + steps, by omega⟩
          (rawRelationSlotWirePrefix w (cursor.val + steps)) } := by
  induction steps generalizing cursor bits head with
  | zero => simp [hbits]
  | succ steps ih =>
      have hcursor : cursor.val < rawRelationSlotWireLength n m ell k := by omega
      have hstep :
          TapeConfig.step (rawRelationSlotWireRuntimeMachine hell)
              { tape := tape, head := head, state := .load cursor bits } =
            { tape := tape, head := head + 1,
              state := .load ⟨cursor.val + 1, by omega⟩
                (Function.update bits ⟨cursor.val, hcursor⟩ (tape head)) } := by
        simp [rawRelationSlotWireRuntimeMachine, TapeConfig.step,
          TapeConfig.move, hcursor]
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

theorem rawRelationSlotWireRuntimeMachine_run_evaluate
    {n m ell k : ℕ} (hell : 1 ≤ ell) (steps : ℕ)
    (state : RawRelationSlotRuntimeState n m ell k)
    (head : ℕ) (tape : ℕ → Bool) :
    TapeConfig.run (rawRelationSlotWireRuntimeMachine hell) steps
        { tape := tape, head := head, state := .evaluate state } =
      { tape := tape, head := head,
        state := .evaluate (rawRelationSlotRuntimeRun hell steps state) } := by
  induction steps generalizing state with
  | zero => rfl
  | succ steps ih =>
      rw [TapeConfig.run_succ]
      simp [rawRelationSlotWireRuntimeMachine, TapeConfig.step,
        TapeConfig.move, rawRelationSlotRuntimeRun]
      exact ih (state := rawRelationSlotRuntimeStep state)

theorem rawRelationSlotWireRuntimeMachine_run_input
    {n m ell k : ℕ} (hell : 1 ≤ ell)
    (source : Fin (m * (n + 1)) → Bool)
    (slot : RawCandidatePairScanSlot m ell k) :
    TapeConfig.run (rawRelationSlotWireRuntimeMachine hell)
        (rawRelationSlotWireLength n m ell k + 1 +
          rawRelationSlotRuntimeTransitionCount (n := n) (m := m) (ell := ell) (k := k)
            (rawRelationSlotWireDecode (n := n) (m := m) (ell := ell) (k := k)
              (fun i => (rawRelationSlotWireInput source slot).getD i.val false)))
        (TapeConfig.loadWord false
          (rawRelationSlotWireRuntimeInitial
            (n := n) (m := m) (ell := ell) (k := k))
          (rawRelationSlotWireInput source slot)) =
      { tape := (TapeConfig.loadWord false
          (rawRelationSlotWireRuntimeInitial
            (n := n) (m := m) (ell := ell) (k := k))
          (rawRelationSlotWireInput source slot)).tape,
        head := rawRelationSlotWireLength n m ell k,
        state := .evaluate (.halted
          (rawRelationSlotRuntimeRawWord?
            (rawRelationSlotWireDecode (n := n) (m := m) (ell := ell) (k := k)
              (fun i => (rawRelationSlotWireInput source slot).getD i.val false)))) } := by
  let w := rawRelationSlotWireInput source slot
  let bits : Fin (rawRelationSlotWireLength n m ell k) → Bool :=
    fun i => w.getD i.val false
  have hw : w.length = rawRelationSlotWireLength n m ell k := by
    exact rawRelationSlotWireInput_length source slot
  have hbits : rawRelationSlotWirePrefix (L := rawRelationSlotWireLength n m ell k) w 0 =
      (fun _ : Fin (rawRelationSlotWireLength n m ell k) => false) := by
    funext i
    simp [rawRelationSlotWirePrefix]
  have hread := rawRelationSlotWireRuntimeMachine_run_load hell w
    (cursor := ⟨0, by omega⟩) (steps := rawRelationSlotWireLength n m ell k)
    (by simp) (bits := rawRelationSlotWirePrefix
      (L := rawRelationSlotWireLength n m ell k) w 0) (by rfl) 0
    (TapeConfig.loadWord false
      (rawRelationSlotWireRuntimeInitial
        (n := n) (m := m) (ell := ell) (k := k)) w).tape
    (by intro i; simp [TapeConfig.loadWord, w])
  have hinit :
      (rawRelationSlotWireRuntimeInitial
        (n := n) (m := m) (ell := ell) (k := k)) =
        .load ⟨0, by omega⟩ (rawRelationSlotWirePrefix
          (L := rawRelationSlotWireLength n m ell k) w 0) := by
    simp [rawRelationSlotWireRuntimeInitial, hbits]
  rw [hinit] at hread
  have hread' :
      TapeConfig.run (rawRelationSlotWireRuntimeMachine hell)
          (rawRelationSlotWireLength n m ell k)
          { tape := (TapeConfig.loadWord false
              (RawRelationSlotWireRuntimeState.load
                (n := n) (m := m) (ell := ell) (k := k)
                ⟨0, by omega⟩ (rawRelationSlotWirePrefix
                  (L := rawRelationSlotWireLength n m ell k) w 0) :
                RawRelationSlotWireRuntimeState n m ell k) w).tape,
            head := 0,
            state := RawRelationSlotWireRuntimeState.load
              (n := n) (m := m) (ell := ell) (k := k)
              ⟨0, by omega⟩ (rawRelationSlotWirePrefix
                (L := rawRelationSlotWireLength n m ell k) w 0) } =
        { tape := (TapeConfig.loadWord false
              (RawRelationSlotWireRuntimeState.load
                (n := n) (m := m) (ell := ell) (k := k)
                ⟨0, by omega⟩ (rawRelationSlotWirePrefix
                  (L := rawRelationSlotWireLength n m ell k) w 0) :
                RawRelationSlotWireRuntimeState n m ell k) w).tape,
          head := rawRelationSlotWireLength n m ell k,
          state := RawRelationSlotWireRuntimeState.load
            (n := n) (m := m) (ell := ell) (k := k)
            ⟨rawRelationSlotWireLength n m ell k, by omega⟩
            (rawRelationSlotWirePrefix
              (L := rawRelationSlotWireLength n m ell k) w
              (rawRelationSlotWireLength n m ell k)) } := by
    simpa [Nat.zero_add] using hread
  have hprefix :
      rawRelationSlotWirePrefix (L := rawRelationSlotWireLength n m ell k) w
          (rawRelationSlotWireLength n m ell k) = bits := by
    funext i
    simp [rawRelationSlotWirePrefix, bits, hw, i.isLt]
  have hload :
      TapeConfig.run (rawRelationSlotWireRuntimeMachine hell) 1
          { tape := (TapeConfig.loadWord false
              (RawRelationSlotWireRuntimeState.load
                (n := n) (m := m) (ell := ell) (k := k)
                ⟨0, by omega⟩ (rawRelationSlotWirePrefix
                  (L := rawRelationSlotWireLength n m ell k) w 0) :
                RawRelationSlotWireRuntimeState n m ell k) w).tape,
            head := rawRelationSlotWireLength n m ell k,
            state := RawRelationSlotWireRuntimeState.load
              (n := n) (m := m) (ell := ell) (k := k)
              ⟨rawRelationSlotWireLength n m ell k, by omega⟩
              (rawRelationSlotWirePrefix
                (L := rawRelationSlotWireLength n m ell k) w
                (rawRelationSlotWireLength n m ell k)) } =
        { tape := (TapeConfig.loadWord false
              (RawRelationSlotWireRuntimeState.load
                (n := n) (m := m) (ell := ell) (k := k)
                ⟨0, by omega⟩ (rawRelationSlotWirePrefix
                  (L := rawRelationSlotWireLength n m ell k) w 0) :
                RawRelationSlotWireRuntimeState n m ell k) w).tape,
          head := rawRelationSlotWireLength n m ell k,
          state := RawRelationSlotWireRuntimeState.evaluate
            (rawRelationSlotRuntimeInitial (rawRelationSlotWireDecode bits)) } := by
    rw [TapeConfig.run_succ]
    simp [rawRelationSlotWireRuntimeMachine, TapeConfig.step,
      TapeConfig.move, hprefix]
  rw [hinit]
  change TapeConfig.run (rawRelationSlotWireRuntimeMachine hell)
      (rawRelationSlotWireLength n m ell k + 1 +
        rawRelationSlotRuntimeTransitionCount
          (rawRelationSlotWireDecode bits))
      (TapeConfig.loadWord false
        (RawRelationSlotWireRuntimeState.load
          (n := n) (m := m) (ell := ell) (k := k)
          ⟨0, by omega⟩ (rawRelationSlotWirePrefix
            (L := rawRelationSlotWireLength n m ell k) w 0) :
          RawRelationSlotWireRuntimeState n m ell k) w) =
    { tape := (TapeConfig.loadWord false
        (RawRelationSlotWireRuntimeState.load
          (n := n) (m := m) (ell := ell) (k := k)
          ⟨0, by omega⟩ (rawRelationSlotWirePrefix
            (L := rawRelationSlotWireLength n m ell k) w 0) :
          RawRelationSlotWireRuntimeState n m ell k) w).tape,
      head := rawRelationSlotWireLength n m ell k,
      state := RawRelationSlotWireRuntimeState.evaluate (.halted
        (rawRelationSlotRuntimeRawWord?
          (rawRelationSlotWireDecode bits))) }
  rw [show rawRelationSlotWireLength n m ell k + 1 +
        rawRelationSlotRuntimeTransitionCount
          (rawRelationSlotWireDecode bits) =
      rawRelationSlotWireLength n m ell k +
        (1 + rawRelationSlotRuntimeTransitionCount
          (rawRelationSlotWireDecode bits)) by omega]
  have hconfig :
      TapeConfig.run (rawRelationSlotWireRuntimeMachine hell)
          (rawRelationSlotWireLength n m ell k)
          (TapeConfig.loadWord false
            (RawRelationSlotWireRuntimeState.load
              (n := n) (m := m) (ell := ell) (k := k)
              ⟨0, by omega⟩ (rawRelationSlotWirePrefix
                (L := rawRelationSlotWireLength n m ell k) w 0) :
              RawRelationSlotWireRuntimeState n m ell k) w) =
        TapeConfig.run (rawRelationSlotWireRuntimeMachine hell)
          (rawRelationSlotWireLength n m ell k)
          { tape := (TapeConfig.loadWord false
              (RawRelationSlotWireRuntimeState.load
                (n := n) (m := m) (ell := ell) (k := k)
                ⟨0, by omega⟩ (rawRelationSlotWirePrefix
                  (L := rawRelationSlotWireLength n m ell k) w 0) :
                RawRelationSlotWireRuntimeState n m ell k) w).tape,
            head := 0,
            state := RawRelationSlotWireRuntimeState.load
              (n := n) (m := m) (ell := ell) (k := k)
              ⟨0, by omega⟩ (rawRelationSlotWirePrefix
                (L := rawRelationSlotWireLength n m ell k) w 0) } := by
    rfl
  rw [TapeConfig.run_add, hconfig, hread', TapeConfig.run_add, hload]
  have heval := rawRelationSlotWireRuntimeMachine_run_evaluate hell
    (rawRelationSlotRuntimeTransitionCount (rawRelationSlotWireDecode bits))
    (rawRelationSlotRuntimeInitial (rawRelationSlotWireDecode bits))
    (rawRelationSlotWireLength n m ell k)
    (TapeConfig.loadWord false
      (RawRelationSlotWireRuntimeState.load
        (n := n) (m := m) (ell := ell) (k := k)
        ⟨0, by omega⟩ (rawRelationSlotWirePrefix
          (L := rawRelationSlotWireLength n m ell k) w 0) :
        RawRelationSlotWireRuntimeState n m ell k) w).tape
  rw [heval]
  rw [rawRelationSlotRuntimeRun_initial_eq_rawWord hell
    (rawRelationSlotWireDecode bits)]

end
end ComputationalEncoding
end UniqueGames.KMS
