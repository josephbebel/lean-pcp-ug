import Boolean.Cube.Functions
import UniqueGames.KMS.Raw.Transport.SlotWire
import UniqueGames.KMS.Raw.Slot.Words

/-!
# UniqueGames.KMS: fixed-control source/candidate slot-stream runtime

This leaf composes the explicit source/candidate/cube slot wire with the bounded raw slot
runtime and an outer finite cursor.  The outer machine stores only the slot cursor and the
emitted raw words; source validity, candidate witnesses, and semantic color equivalences remain
on the Boolean input wire and in the already-validated raw runtime.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open PCP.BGHSV05

noncomputable section

inductive RawRelationSlotStreamRuntimeState (N n m ell k : ℕ) where
  | load (slot : Fin (N + 1))
      (index : Fin (rawRelationSlotWireLength n m ell k + 1))
      (bits : Fin (rawRelationSlotWireLength n m ell k) → Bool)
      (emitted : Finset (RawRelationSlotRuntimeWord m ell k)) :
      RawRelationSlotStreamRuntimeState N n m ell k
  | evaluate (slot : Fin (N + 1))
      (state : RawRelationSlotRuntimeState n m ell k)
      (emitted : Finset (RawRelationSlotRuntimeWord m ell k)) :
      RawRelationSlotStreamRuntimeState N n m ell k
  | halted (table : Finset (RawRelationSlotRuntimeWord m ell k)) :
      RawRelationSlotStreamRuntimeState N n m ell k
  deriving DecidableEq, Fintype

def rawRelationSlotStreamRuntimeMachine
    {N n m ell k : ℕ} (hell : 1 ≤ ell) :
    TuringMachine Bool (RawRelationSlotStreamRuntimeState N n m ell k) :=
  { δ := fun state cell =>
      match state with
      | .load slot index bits emitted =>
          if hslot : slot.val < N then
            if hindex : index.val < rawRelationSlotWireLength n m ell k then
              (.load slot ⟨index.val + 1, by omega⟩
                (Function.update bits ⟨index.val, hindex⟩ cell) emitted, cell, .right)
            else
              (.evaluate slot
                (rawRelationSlotRuntimeInitial (rawRelationSlotWireDecode bits)) emitted,
                cell, .stay)
          else
            (.halted emitted, cell, .stay)
      | .evaluate slot state emitted =>
          match state with
          | .halted result =>
              let emitted' := match result with
                | none => emitted
                | some word => insert word emitted
              if hslot : slot.val < N then
                (.load ⟨slot.val + 1, by omega⟩ ⟨0, by omega⟩ (fun _ => false) emitted',
                  cell, .stay)
              else
                (.halted emitted', cell, .stay)
          | _ => (.evaluate slot (rawRelationSlotRuntimeStep state) emitted,
              cell, .stay)
      | .halted table => (.halted table, cell, .stay) }

def rawRelationSlotStreamRuntimeInitial
    {N n m ell k : ℕ} :
    RawRelationSlotStreamRuntimeState N n m ell k :=
  .load ⟨0, by omega⟩ ⟨0, by omega⟩ (fun _ => false) ∅

theorem rawRelationSlotStreamRuntimeMachine_run_load
    {N n m ell k : ℕ} (hell : 1 ≤ ell)
    (slot : Fin (N + 1)) (hslot : slot.val < N)
    (w : List Bool) (cursor : Fin (rawRelationSlotWireLength n m ell k + 1))
    (steps : ℕ) (hsteps : cursor.val + steps ≤ rawRelationSlotWireLength n m ell k)
    (bits : Fin (rawRelationSlotWireLength n m ell k) → Bool)
    (hbits : bits = rawRelationSlotWirePrefix w cursor.val)
    (emitted : Finset (RawRelationSlotRuntimeWord m ell k))
    (head : ℕ) (tape : ℕ → Bool)
    (htape : ∀ i, cursor.val + i < rawRelationSlotWireLength n m ell k →
      tape (head + i) = w.getD (cursor.val + i) false) :
    TapeConfig.run (rawRelationSlotStreamRuntimeMachine hell) steps
        { tape := tape, head := head,
          state := .load slot cursor bits emitted } =
      { tape := tape, head := head + steps,
        state := .load slot ⟨cursor.val + steps, by omega⟩
          (rawRelationSlotWirePrefix w (cursor.val + steps)) emitted } := by
  induction steps generalizing cursor bits head with
  | zero => simp [hbits]
  | succ steps ih =>
      have hcursor : cursor.val < rawRelationSlotWireLength n m ell k := by omega
      have hstep :
          TapeConfig.step (rawRelationSlotStreamRuntimeMachine hell)
              { tape := tape, head := head,
                state := .load slot cursor bits emitted } =
            { tape := tape, head := head + 1,
              state := .load slot ⟨cursor.val + 1, by omega⟩
                (Function.update bits ⟨cursor.val, hcursor⟩ (tape head)) emitted } := by
        simp [rawRelationSlotStreamRuntimeMachine, TapeConfig.step,
          TapeConfig.move, hslot, hcursor]
      rw [TapeConfig.run_succ, hstep]
      have hbits' :
          Function.update bits ⟨cursor.val, hcursor⟩ (tape head) =
            rawRelationSlotWirePrefix w (cursor.val + 1) := by
        have hzero : tape head = w.getD cursor.val false := by
          simpa using htape 0 (by omega)
        rw [hbits, hzero]
        simpa using rawRelationSlotWirePrefix_succ w cursor.val hcursor
      have hsteps' : (cursor.val + 1) + steps ≤ rawRelationSlotWireLength n m ell k := by
        omega
      have htape' : ∀ i, (cursor.val + 1) + i <
          rawRelationSlotWireLength n m ell k →
          tape (head + 1 + i) =
            w.getD ((cursor.val + 1) + i) false := by
        intro i hi
        have h := htape (1 + i) (by omega)
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h
      have hrest := ih (cursor := ⟨cursor.val + 1, by omega⟩)
        (bits := Function.update bits ⟨cursor.val, hcursor⟩ (tape head))
        (head := head + 1) hsteps' hbits' htape'
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrest

theorem rawRelationSlotStreamRuntimeMachine_run_evaluate
    {N n m ell k : ℕ} (hell : 1 ≤ ell) (steps : ℕ)
    (slot : Fin (N + 1))
    (state : RawRelationSlotRuntimeState n m ell k)
    (emitted : Finset (RawRelationSlotRuntimeWord m ell k))
    (head : ℕ) (tape : ℕ → Bool)
    (hsafe : ∀ i, i < steps →
      ∀ result, rawRelationSlotRuntimeRun hell i state ≠ .halted result) :
    TapeConfig.run (rawRelationSlotStreamRuntimeMachine hell) steps
        { tape := tape, head := head,
          state := .evaluate slot state emitted } =
      { tape := tape, head := head,
        state := .evaluate slot (rawRelationSlotRuntimeRun hell steps state) emitted } := by
  induction steps generalizing state with
  | zero => rfl
  | succ steps ih =>
      rw [TapeConfig.run_succ]
      have hstep :
          TapeConfig.step (rawRelationSlotStreamRuntimeMachine hell)
              { tape := tape, head := head,
                state := .evaluate slot state emitted } =
            { tape := tape, head := head,
              state := .evaluate slot (rawRelationSlotRuntimeStep state) emitted } := by
        cases state with
        | constraint state =>
            simp [rawRelationSlotStreamRuntimeMachine, TapeConfig.step,
              TapeConfig.move]
        | cloud buffer raw state =>
            simp [rawRelationSlotStreamRuntimeMachine, TapeConfig.step,
              TapeConfig.move]
        | halted result =>
            have hbad := hsafe 0 (by omega) result
            exact (hbad rfl).elim
      rw [hstep]
      have hsafe' : ∀ i, i < steps →
          ∀ result,
            rawRelationSlotRuntimeRun hell i
                (rawRelationSlotRuntimeStep state) ≠ .halted result := by
        intro i hi result hresult
        have h := hsafe (i + 1) (by omega) result
        simpa [rawRelationSlotRuntimeRun] using h hresult
      exact ih (state := rawRelationSlotRuntimeStep state) hsafe'

theorem rawCloudFoldControlRun_initial_ne_halted_of_le
    {n t : ℕ} (c : RawConstraintMaps n t)
    (A B : Boolean.BooleanCube n) (steps : ℕ)
    (hsteps : steps ≤ 3 * (rawCloudScanPairs n).length) :
    ∀ result, rawCloudFoldControlRun c A B steps
        (.read ⟨0, by omega⟩ false) ≠ .halted result := by
  intro result hrun
  let q := steps / 3
  let r := steps % 3
  have hrlt : r < 3 := by
    exact Nat.mod_lt _ (by omega)
  have hdecomp : steps = 3 * q + r := by
    dsimp [q, r]
    omega
  have hq : q ≤ (rawCloudScanPairs n).length := by
    have hq' : steps / 3 ≤ (3 * (rawCloudScanPairs n).length) / 3 :=
      Nat.div_le_div_right hsteps
    simpa [q] using hq'
  have hqnn : q ≤ n * n := by
    simpa [rawCloudScanPairs_length] using hq
  let pairs := (rawCloudScanPairs n).take q
  have hpairsLength : pairs.length = q := by
    simp [pairs, List.length_take, hq]
  have hpairs : ∀ (i : ℕ) (hi : i < pairs.length),
      rawCloudFoldPairAt ⟨0 + i, by omega⟩ = pairs.get ⟨i, hi⟩ := by
    intro i hi
    have hiq : i < q := by simpa [pairs, hpairsLength] using hi
    have hi' : i < n * n := by omega
    have hindex : (⟨0 + i, by omega⟩ : Fin (n * n)) = ⟨i, hi'⟩ := by
      apply Fin.ext
      simp
    rw [hindex]
    simp [pairs, rawCloudFoldPairAt, hiq]
  have hqfin : q < n * n + 1 := by
    exact Nat.lt_succ_of_le hqnn
  have hbase :
      rawCloudFoldControlRun c A B (3 * q)
          (.read ⟨0, by omega⟩ false) =
        .read ⟨q, hqfin⟩ (pairs.any (rawCloudScanHit? c A B)) := by
    have hrun' := rawCloudFoldControlRun_pairs c A B pairs
      ⟨0, by omega⟩ (by simpa [hpairsLength] using hqnn) hpairs false
    simpa [hpairsLength, Bool.false_or] using hrun'
  rw [hdecomp, rawCloudFoldControlRun_add, hbase] at hrun
  have hqeq : q = (rawCloudScanPairs n).length ∨ q < (rawCloudScanPairs n).length :=
    Nat.eq_or_lt_of_le hq
  by_cases hrzero : r = 0
  · rw [hrzero] at hrun
    simp [rawCloudFoldControlRun] at hrun
  · by_cases hrone : r = 1
    · have hqlt : q < (rawCloudScanPairs n).length := by
        by_contra hnot
        have hqe : q = (rawCloudScanPairs n).length := by
          exact Nat.le_antisymm hq (Nat.le_of_not_gt hnot)
        omega
      have hq_lt : q < n * n := by
        simpa [rawCloudScanPairs_length] using hqlt
      rw [hrone] at hrun
      simp [rawCloudFoldControlRun, rawCloudFoldControlStep, hq_lt] at hrun
    · have hrTwo : r = 2 := by omega
      have hqlt : q < (rawCloudScanPairs n).length := by
        by_contra hnot
        have hqe : q = (rawCloudScanPairs n).length := by
          exact Nat.le_antisymm hq (Nat.le_of_not_gt hnot)
        omega
      have hq_lt : q < n * n := by
        simpa [rawCloudScanPairs_length] using hqlt
      rw [hrTwo] at hrun
      simp [rawCloudFoldControlRun, rawCloudFoldControlStep, hq_lt] at hrun

theorem rawRelationSlotRuntimeRun_cloud_control
    {n m ell k : ℕ} (hell : 1 ≤ ell)
    (buffer : RawRelationSlotWireBuffer n m ell k)
    (raw : RawConstraintMaps (2 ^ ell) (2 ^ (ell - 1)))
    (state : RawCloudFoldState (2 ^ ell)) (steps : ℕ)
    (hsafe : ∀ i, i < steps →
      ∀ found,
        rawCloudFoldControlRun raw buffer.slot.leftCube buffer.slot.rightCube i state ≠
          .halted found) :
    rawRelationSlotRuntimeRun hell steps (.cloud buffer raw state) =
      .cloud buffer raw
        (rawCloudFoldControlRun raw buffer.slot.leftCube buffer.slot.rightCube steps state) := by
  induction steps generalizing state with
  | zero => rfl
  | succ steps ih =>
      have hstep :
          rawRelationSlotRuntimeRun hell 1 (.cloud buffer raw state) =
            .cloud buffer raw
              (rawCloudFoldControlStep raw buffer.slot.leftCube buffer.slot.rightCube state) := by
        have hcurrent := hsafe 0 (by omega)
        cases state with
        | read index found =>
            simp [rawRelationSlotRuntimeRun, rawRelationSlotRuntimeStep,
              rawCloudFoldControlStep]
        | checkRight index found leftBit =>
            simp [rawRelationSlotRuntimeRun, rawRelationSlotRuntimeStep,
              rawCloudFoldControlStep]
        | checkAccept index found leftBit rightBit =>
            simp [rawRelationSlotRuntimeRun, rawRelationSlotRuntimeStep,
              rawCloudFoldControlStep]
        | halted found =>
            exact (hcurrent found rfl).elim
      rw [show steps + 1 = 1 + steps by omega,
        rawRelationSlotRuntimeRun_add, hstep]
      have hsafe' : ∀ i, i < steps →
          ∀ found,
            rawCloudFoldControlRun raw buffer.slot.leftCube buffer.slot.rightCube i
                (rawCloudFoldControlStep raw buffer.slot.leftCube buffer.slot.rightCube state) ≠
              .halted found := by
        intro i hi found hfound
        have h := hsafe (i + 1) (by omega) found
        simpa [rawCloudFoldControlRun] using h hfound
      simpa [rawCloudFoldControlRun, Nat.add_comm] using
        (ih (state := rawCloudFoldControlStep raw buffer.slot.leftCube buffer.slot.rightCube state)
          hsafe')

theorem rawRelationSlotRuntimeRun_initial_ne_halted_before_count
    {n m ell k : ℕ} (hell : 1 ≤ ell)
    (buffer : RawRelationSlotWireBuffer n m ell k) (steps : ℕ)
    (hsteps : steps < rawRelationSlotRuntimeTransitionCount buffer) :
    ∀ result,
      rawRelationSlotRuntimeRun hell steps
          (rawRelationSlotRuntimeInitial buffer) ≠ .halted result := by
  intro result hrun
  cases hresult : rawRelationSlotConstraintResult? buffer with
  | none =>
      have hcount : rawRelationSlotRuntimeTransitionCount buffer = 12 := by
        simp [rawRelationSlotRuntimeTransitionCount, hresult]
      have hle : steps ≤ 11 := by omega
      have hprefix := rawRelationSlotRuntimeRun_constraint hell
        ⟨11, by omega⟩ (rawRelationSlotConstraintInitial buffer) steps hle
      have hprefix' :
          rawRelationSlotRuntimeRun hell steps (rawRelationSlotRuntimeInitial buffer) =
            .constraint ⟨11 - steps, by omega⟩
              (rawRelationSlotConstraintRun hell steps
                (rawRelationSlotConstraintInitial buffer)) := by
        simpa [rawRelationSlotRuntimeInitial] using hprefix
      rw [hprefix'] at hrun
      cases hrun
  | some raw =>
      have hcount : rawRelationSlotRuntimeTransitionCount buffer =
          rawCloudMicroScanTransitionCount ell + 13 := by
        simp [rawRelationSlotRuntimeTransitionCount, hresult]
      rw [hcount] at hsteps
      by_cases hsmall : steps ≤ 11
      · have hprefix := rawRelationSlotRuntimeRun_constraint hell
          ⟨11, by omega⟩ (rawRelationSlotConstraintInitial buffer) steps hsmall
        have hprefix' :
            rawRelationSlotRuntimeRun hell steps (rawRelationSlotRuntimeInitial buffer) =
              .constraint ⟨11 - steps, by omega⟩
                (rawRelationSlotConstraintRun hell steps
                  (rawRelationSlotConstraintInitial buffer)) := by
          simpa [rawRelationSlotRuntimeInitial] using hprefix
        rw [hprefix'] at hrun
        cases hrun
      · have h12 : 12 ≤ steps := by omega
        let j := steps - 12
        have hdecomp : steps = 12 + j := by
          dsimp [j]
          omega
        have hj : j ≤ rawCloudMicroScanTransitionCount ell := by
          dsimp [j]
          omega
        have hprefix12 :
            rawRelationSlotRuntimeRun hell 12 (rawRelationSlotRuntimeInitial buffer) =
              .cloud buffer raw (.read ⟨0, by omega⟩ false) := by
          rw [show (12 : ℕ) = 11 + 1 by omega,
            rawRelationSlotRuntimeRun_add]
          have hconstraint :
              rawRelationSlotRuntimeRun hell 11 (rawRelationSlotRuntimeInitial buffer) =
                .constraint ⟨0, by omega⟩
                  (rawRelationSlotConstraintRun hell 11
                    (rawRelationSlotConstraintInitial buffer)) := by
            simpa [rawRelationSlotRuntimeInitial] using
              (rawRelationSlotRuntimeRun_constraint hell
                ⟨11, by omega⟩ (rawRelationSlotConstraintInitial buffer) 11 (by simp))
          rw [hconstraint, rawRelationSlotConstraintRun_initial_eq_result]
          simp [rawRelationSlotRuntimeRun, rawRelationSlotRuntimeStep, hresult]
        have hsafeCloud : ∀ i, i < j → ∀ found,
            rawCloudFoldControlRun raw buffer.slot.leftCube buffer.slot.rightCube i
                (.read ⟨0, by omega⟩ false) ≠ .halted found := by
          intro i hi found
          have hM : rawCloudMicroScanTransitionCount ell =
              3 * (rawCloudScanPairs (2 ^ ell)).length + 1 := by
            simp [rawCloudMicroScanTransitionCount]
          rw [hM] at hj
          exact rawCloudFoldControlRun_initial_ne_halted_of_le raw
            buffer.slot.leftCube buffer.slot.rightCube i (by omega) found
        have hcloud := rawRelationSlotRuntimeRun_cloud_control hell
          buffer raw (.read ⟨0, by omega⟩ false) j hsafeCloud
        rw [hdecomp, rawRelationSlotRuntimeRun_add, hprefix12, hcloud] at hrun
        cases hrun

theorem rawRelationSlotStreamRuntimeMachine_run_slot_nonfinal
    {N n m ell k : ℕ} (hell : 1 ≤ ell)
    (source : Fin (m * (n + 1)) → Bool)
    (slot : RawCandidatePairScanSlot m ell k)
    (slotIndex : Fin (N + 1))
    (hslot : slotIndex.val < N)
    (emitted : Finset (RawRelationSlotRuntimeWord m ell k))
    (head : ℕ) (tape : ℕ → Bool)
    (htape : ∀ i, i < rawRelationSlotWireLength n m ell k →
      tape (head + i) = (rawRelationSlotWireInput source slot).getD i false) :
    let w := rawRelationSlotWireInput source slot
    let bits : Fin (rawRelationSlotWireLength n m ell k) → Bool :=
      fun i => w.getD i.val false
    let buffer := rawRelationSlotWireDecode bits
    let runtimeSteps := rawRelationSlotRuntimeTransitionCount buffer
    let result := rawRelationSlotRuntimeRawWord? buffer
    let emitted' := match result with
      | none => emitted
      | some word => insert word emitted
    TapeConfig.run (rawRelationSlotStreamRuntimeMachine hell)
        (rawRelationSlotWireLength n m ell k + 1 + runtimeSteps + 1)
        { tape := tape, head := head,
          state := RawRelationSlotStreamRuntimeState.load
            (N := N) (n := n) (m := m) (ell := ell) (k := k)
            slotIndex ⟨0, by omega⟩ (fun _ => false) emitted } =
      { tape := tape, head := head + rawRelationSlotWireLength n m ell k,
        state := RawRelationSlotStreamRuntimeState.load
          (N := N) (n := n) (m := m) (ell := ell) (k := k)
          ⟨slotIndex.val + 1, by omega⟩ ⟨0, by omega⟩
          (fun _ => false) emitted' } := by
  dsimp only
  let w := rawRelationSlotWireInput source slot
  let bits : Fin (rawRelationSlotWireLength n m ell k) → Bool :=
    fun i => w.getD i.val false
  let buffer := rawRelationSlotWireDecode bits
  let runtimeSteps := rawRelationSlotRuntimeTransitionCount buffer
  let result := rawRelationSlotRuntimeRawWord? buffer
  let emitted' := match result with
    | none => emitted
    | some word => insert word emitted
  have hw : w.length = rawRelationSlotWireLength n m ell k := by
    exact rawRelationSlotWireInput_length source slot
  have hbits0 :
      rawRelationSlotWirePrefix w 0 =
        (fun _ : Fin (rawRelationSlotWireLength n m ell k) => false) := by
    funext i
    simp [rawRelationSlotWirePrefix]
  have hload := rawRelationSlotStreamRuntimeMachine_run_load
    (N := N) (n := n) (m := m) (ell := ell) (k := k) hell
    (slot := slotIndex) hslot w
    (cursor := ⟨0, by omega⟩) (steps := rawRelationSlotWireLength n m ell k)
    (by simp) (bits := fun _ => false) (by simpa using hbits0.symm) emitted head tape
    (htape := by
      intro i hi
      simpa [w] using htape i (by simpa using hi))
  have hprefix :
      rawRelationSlotWirePrefix w (rawRelationSlotWireLength n m ell k) = bits := by
    funext i
    simp [rawRelationSlotWirePrefix, bits, hw, i.isLt]
  have hload' :
      TapeConfig.run (rawRelationSlotStreamRuntimeMachine hell)
          (rawRelationSlotWireLength n m ell k)
          { tape := tape, head := head,
            state := .load slotIndex ⟨0, by omega⟩ (fun _ => false) emitted } =
        { tape := tape, head := head + rawRelationSlotWireLength n m ell k,
          state := .load slotIndex ⟨rawRelationSlotWireLength n m ell k, by omega⟩
            bits emitted } := by
    simpa [hprefix, Nat.zero_add] using hload
  have hterminal :
      TapeConfig.run (rawRelationSlotStreamRuntimeMachine hell) 1
          { tape := tape, head := head + rawRelationSlotWireLength n m ell k,
            state := .load slotIndex ⟨rawRelationSlotWireLength n m ell k, by omega⟩
              bits emitted } =
        { tape := tape, head := head + rawRelationSlotWireLength n m ell k,
          state := .evaluate slotIndex (rawRelationSlotRuntimeInitial buffer) emitted } := by
    rw [TapeConfig.run_succ]
    simp [rawRelationSlotStreamRuntimeMachine, TapeConfig.step,
      TapeConfig.move, hslot, bits, buffer]
  have hsafe : ∀ i, i < runtimeSteps → ∀ result,
      rawRelationSlotRuntimeRun hell i (rawRelationSlotRuntimeInitial buffer) ≠
        .halted result := by
    intro i hi result'
    exact rawRelationSlotRuntimeRun_initial_ne_halted_before_count
      hell buffer i hi result'
  have hevaluate := rawRelationSlotStreamRuntimeMachine_run_evaluate hell runtimeSteps
    slotIndex (rawRelationSlotRuntimeInitial buffer) emitted
    (head + rawRelationSlotWireLength n m ell k) tape hsafe
  have hruntime := rawRelationSlotRuntimeRun_initial_eq_rawWord hell buffer
  have hhandoff :
      TapeConfig.run (rawRelationSlotStreamRuntimeMachine hell) 1
          { tape := tape, head := head + rawRelationSlotWireLength n m ell k,
            state := RawRelationSlotStreamRuntimeState.evaluate
              (N := N) (n := n) (m := m) (ell := ell) (k := k)
              slotIndex (.halted result) emitted } =
        { tape := tape, head := head + rawRelationSlotWireLength n m ell k,
          state := RawRelationSlotStreamRuntimeState.load
            (N := N) (n := n) (m := m) (ell := ell) (k := k)
            ⟨slotIndex.val + 1, by omega⟩ ⟨0, by omega⟩
            (fun _ => false) emitted' } := by
    rw [TapeConfig.run_succ]
    simp [rawRelationSlotStreamRuntimeMachine, TapeConfig.step,
      TapeConfig.move, hslot, result, emitted']
  have htotal :
      TapeConfig.run (rawRelationSlotStreamRuntimeMachine hell)
          (rawRelationSlotWireLength n m ell k + 1 + runtimeSteps + 1)
          { tape := tape, head := head,
            state := RawRelationSlotStreamRuntimeState.load
              (N := N) (n := n) (m := m) (ell := ell) (k := k)
              slotIndex ⟨0, by omega⟩ (fun _ => false) emitted } =
        TapeConfig.run (rawRelationSlotStreamRuntimeMachine hell) 1
          (TapeConfig.run (rawRelationSlotStreamRuntimeMachine hell) runtimeSteps
            (TapeConfig.run (rawRelationSlotStreamRuntimeMachine hell) 1
              (TapeConfig.run (rawRelationSlotStreamRuntimeMachine hell)
                (rawRelationSlotWireLength n m ell k)
                { tape := tape, head := head,
                  state := RawRelationSlotStreamRuntimeState.load
                    (N := N) (n := n) (m := m) (ell := ell) (k := k)
                    slotIndex ⟨0, by omega⟩ (fun _ => false) emitted }))) := by
    calc
      _ = TapeConfig.run (rawRelationSlotStreamRuntimeMachine hell) 1
          (TapeConfig.run (rawRelationSlotStreamRuntimeMachine hell)
            ((1 + rawRelationSlotWireLength n m ell k) + runtimeSteps)
            { tape := tape, head := head,
              state := RawRelationSlotStreamRuntimeState.load
                (N := N) (n := n) (m := m) (ell := ell) (k := k)
                slotIndex ⟨0, by omega⟩ (fun _ => false) emitted }) := by
        rw [show rawRelationSlotWireLength n m ell k + 1 + runtimeSteps + 1 =
            ((1 + rawRelationSlotWireLength n m ell k) + runtimeSteps) + 1 by omega,
          TapeConfig.run_add]
      _ = TapeConfig.run (rawRelationSlotStreamRuntimeMachine hell) 1
          (TapeConfig.run (rawRelationSlotStreamRuntimeMachine hell) runtimeSteps
            (TapeConfig.run (rawRelationSlotStreamRuntimeMachine hell)
              (1 + rawRelationSlotWireLength n m ell k)
              { tape := tape, head := head,
                state := RawRelationSlotStreamRuntimeState.load
                  (N := N) (n := n) (m := m) (ell := ell) (k := k)
                  slotIndex ⟨0, by omega⟩ (fun _ => false) emitted })) := by
        rw [TapeConfig.run_add]
      _ = TapeConfig.run (rawRelationSlotStreamRuntimeMachine hell) 1
          (TapeConfig.run (rawRelationSlotStreamRuntimeMachine hell) runtimeSteps
            (TapeConfig.run (rawRelationSlotStreamRuntimeMachine hell) 1
              (TapeConfig.run (rawRelationSlotStreamRuntimeMachine hell)
                (rawRelationSlotWireLength n m ell k)
                { tape := tape, head := head,
                  state := RawRelationSlotStreamRuntimeState.load
                    (N := N) (n := n) (m := m) (ell := ell) (k := k)
                    slotIndex ⟨0, by omega⟩ (fun _ => false) emitted }))) := by
        rw [show 1 + rawRelationSlotWireLength n m ell k =
            rawRelationSlotWireLength n m ell k + 1 by omega,
          TapeConfig.run_add]
  rw [htotal, hload', hterminal, hevaluate, hruntime, hhandoff]

theorem rawRelationSlotStreamRuntimeMachine_run_slot_final
    {N n m ell k : ℕ} (hell : 1 ≤ ell)
    (source : Fin (m * (n + 1)) → Bool)
    (slot : RawCandidatePairScanSlot m ell k)
    (slotIndex : Fin (N + 1))
    (hslot : slotIndex.val < N) (hfinal : ¬ slotIndex.val + 1 < N)
    (emitted : Finset (RawRelationSlotRuntimeWord m ell k))
    (head : ℕ) (tape : ℕ → Bool)
    (htape : ∀ i, i < rawRelationSlotWireLength n m ell k →
      tape (head + i) = (rawRelationSlotWireInput source slot).getD i false) :
    let w := rawRelationSlotWireInput source slot
    let bits : Fin (rawRelationSlotWireLength n m ell k) → Bool :=
      fun i => w.getD i.val false
    let buffer := rawRelationSlotWireDecode bits
    let runtimeSteps := rawRelationSlotRuntimeTransitionCount buffer
    let result := rawRelationSlotRuntimeRawWord? buffer
    let emitted' := match result with
      | none => emitted
      | some word => insert word emitted
    TapeConfig.run (rawRelationSlotStreamRuntimeMachine hell)
        (rawRelationSlotWireLength n m ell k + 1 + runtimeSteps + 2)
        { tape := tape, head := head,
          state := RawRelationSlotStreamRuntimeState.load
            (N := N) (n := n) (m := m) (ell := ell) (k := k)
            slotIndex ⟨0, by omega⟩ (fun _ => false) emitted } =
      { tape := tape, head := head + rawRelationSlotWireLength n m ell k,
        state := RawRelationSlotStreamRuntimeState.halted
          (N := N) (n := n) (m := m) (ell := ell) (k := k) emitted' } := by
  dsimp only
  let buffer := rawRelationSlotWireDecode
    (fun i : Fin (rawRelationSlotWireLength n m ell k) =>
      (rawRelationSlotWireInput source slot).getD i.val false)
  let runtimeSteps := rawRelationSlotRuntimeTransitionCount buffer
  let result := rawRelationSlotRuntimeRawWord? buffer
  let emitted' := match result with
    | none => emitted
    | some word => insert word emitted
  have hloadnext := rawRelationSlotStreamRuntimeMachine_run_slot_nonfinal
    (N := N) (n := n) (m := m) (ell := ell) (k := k) hell source slot slotIndex hslot
    emitted head tape htape
  dsimp only at hloadnext
  have hhalt :
      TapeConfig.run (rawRelationSlotStreamRuntimeMachine hell) 1
          { tape := tape, head := head + rawRelationSlotWireLength n m ell k,
            state := RawRelationSlotStreamRuntimeState.load
              (N := N) (n := n) (m := m) (ell := ell) (k := k)
              ⟨slotIndex.val + 1, by omega⟩ ⟨0, by omega⟩
              (fun _ => false) emitted' } =
        { tape := tape, head := head + rawRelationSlotWireLength n m ell k,
          state := RawRelationSlotStreamRuntimeState.halted
            (N := N) (n := n) (m := m) (ell := ell) (k := k) emitted' } := by
    rw [TapeConfig.run_succ]
    simp [rawRelationSlotStreamRuntimeMachine, TapeConfig.step,
      TapeConfig.move, hfinal, emitted']
  have htotal :
      TapeConfig.run (rawRelationSlotStreamRuntimeMachine hell)
          (rawRelationSlotWireLength n m ell k + 1 + runtimeSteps + 2)
          { tape := tape, head := head,
            state := RawRelationSlotStreamRuntimeState.load
              (N := N) (n := n) (m := m) (ell := ell) (k := k)
              slotIndex ⟨0, by omega⟩ (fun _ => false) emitted } =
        TapeConfig.run (rawRelationSlotStreamRuntimeMachine hell) 1
          (TapeConfig.run (rawRelationSlotStreamRuntimeMachine hell)
            (rawRelationSlotWireLength n m ell k + 1 + runtimeSteps + 1)
            { tape := tape, head := head,
              state := RawRelationSlotStreamRuntimeState.load
                (N := N) (n := n) (m := m) (ell := ell) (k := k)
                slotIndex ⟨0, by omega⟩ (fun _ => false) emitted }) := by
    rw [show rawRelationSlotWireLength n m ell k + 1 + runtimeSteps + 2 =
        (rawRelationSlotWireLength n m ell k + 1 + runtimeSteps + 1) + 1 by omega,
      TapeConfig.run_add]
  rw [htotal]
  have hloadnext' :
      TapeConfig.run (rawRelationSlotStreamRuntimeMachine hell)
          (rawRelationSlotWireLength n m ell k + 1 + runtimeSteps + 1)
          { tape := tape, head := head,
            state := RawRelationSlotStreamRuntimeState.load
              (N := N) (n := n) (m := m) (ell := ell) (k := k)
              slotIndex ⟨0, by omega⟩ (fun _ => false) emitted } =
        { tape := tape, head := head + rawRelationSlotWireLength n m ell k,
          state := RawRelationSlotStreamRuntimeState.load
            (N := N) (n := n) (m := m) (ell := ell) (k := k)
            ⟨slotIndex.val + 1, by omega⟩ ⟨0, by omega⟩
            (fun _ => false) emitted' } := by
    simpa [buffer, runtimeSteps, result, emitted'] using hloadnext
  rw [hloadnext', hhalt]

def rawRelationSlotStreamRuntimeInput
    {n m ell k : ℕ}
    (source : Fin (m * (n + 1)) → Bool)
    (slots : List (RawCandidatePairScanSlot m ell k)) : List Bool :=
  slots.flatMap (rawRelationSlotWireInput source)

noncomputable def rawRelationSlotStreamRuntimeSegmentSteps
    {n m ell k : ℕ} (hell : 1 ≤ ell)
    (source : Fin (m * (n + 1)) → Bool) :
    List (RawCandidatePairScanSlot m ell k) → ℕ
  | [] => 1
  | slot :: slots =>
      rawRelationSlotWireLength n m ell k + 1 +
          rawRelationSlotRuntimeTransitionCount
            (rawRelationSlotWireDecode
              (fun i : Fin (rawRelationSlotWireLength n m ell k) =>
                (rawRelationSlotWireInput source slot).getD i.val false)) + 1 +
        rawRelationSlotStreamRuntimeSegmentSteps hell source slots

theorem rawRelationSlotStreamRuntimeInput_cons_getD
    {n m ell k : ℕ}
    (source : Fin (m * (n + 1)) → Bool)
    (slot : RawCandidatePairScanSlot m ell k)
    (slots : List (RawCandidatePairScanSlot m ell k))
    (i : ℕ) :
    (rawRelationSlotStreamRuntimeInput source (slot :: slots)).getD i false =
      if i < rawRelationSlotWireLength n m ell k then
        (rawRelationSlotWireInput source slot).getD i false
      else
        (rawRelationSlotStreamRuntimeInput source slots).getD
          (i - rawRelationSlotWireLength n m ell k) false := by
  simp only [rawRelationSlotStreamRuntimeInput, List.flatMap_cons]
  by_cases hi : i < rawRelationSlotWireLength n m ell k
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append, hi,
      rawRelationSlotWireInput_length]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append, hi,
      rawRelationSlotWireInput_length]

theorem rawRelationSlotStreamRuntimeInput_tail_getD
    {n m ell k : ℕ}
    (source : Fin (m * (n + 1)) → Bool)
    (slot : RawCandidatePairScanSlot m ell k)
    (slots : List (RawCandidatePairScanSlot m ell k))
    (i : ℕ) :
    (rawRelationSlotStreamRuntimeInput source (slot :: slots)).getD
        (rawRelationSlotWireLength n m ell k + i) false =
      (rawRelationSlotStreamRuntimeInput source slots).getD i false := by
  rw [rawRelationSlotStreamRuntimeInput_cons_getD]
  simp [rawRelationSlotWireInput_length]

theorem rawRelationSlotStreamRuntimeMachine_run_segment
    {N n m ell k : ℕ} (hell : 1 ≤ ell)
    (source : Fin (m * (n + 1)) → Bool)
    (start : Fin (N + 1))
    (slots : List (RawCandidatePairScanSlot m ell k))
    (hslots : start.val + slots.length = N)
    (emitted : Finset (RawRelationSlotRuntimeWord m ell k))
    (head : ℕ) (tape : ℕ → Bool)
    (htape : ∀ i, tape (head + i) =
      (rawRelationSlotStreamRuntimeInput source slots).getD i false) :
    TapeConfig.run (rawRelationSlotStreamRuntimeMachine hell)
        (rawRelationSlotStreamRuntimeSegmentSteps hell source slots)
        { tape := tape, head := head,
          state := RawRelationSlotStreamRuntimeState.load
            (N := N) (n := n) (m := m) (ell := ell) (k := k)
            start ⟨0, by omega⟩ (fun _ => false) emitted } =
      { tape := tape, head := head + rawRelationSlotWireLength n m ell k * slots.length,
        state := RawRelationSlotStreamRuntimeState.halted
          (N := N) (n := n) (m := m) (ell := ell) (k := k)
          (emitted ∪
            ((rawRelationSlotWireBuffers source slots).filterMap
              (rawRelationSlotRuntimeRawWord?)).toFinset) } := by
  induction slots generalizing start emitted head with
  | nil =>
      have hstart : start.val = N := by simpa using hslots
      have hnot : ¬ start.val < N := by omega
      simp [rawRelationSlotStreamRuntimeSegmentSteps,
        rawRelationSlotStreamRuntimeMachine, TapeConfig.step, TapeConfig.move, hnot,
        rawRelationSlotWireBuffers]
  | cons slot slots ih =>
      simp only [List.length_cons] at hslots
      have hstart : start.val < N := by
        have hlen : 1 ≤ (slot :: slots).length := by simp
        omega
      have htail : (start.val + 1) + slots.length = N := by omega
      let buffer := rawRelationSlotWireDecode
        (fun i : Fin (rawRelationSlotWireLength n m ell k) =>
          (rawRelationSlotWireInput source slot).getD i.val false)
      let runtimeSteps := rawRelationSlotRuntimeTransitionCount buffer
      let firstSteps := rawRelationSlotWireLength n m ell k + 1 + runtimeSteps + 1
      have htapeSlot : ∀ i, i < rawRelationSlotWireLength n m ell k →
          tape (head + i) = (rawRelationSlotWireInput source slot).getD i false := by
        intro i hi
        have h := htape i
        rw [rawRelationSlotStreamRuntimeInput_cons_getD] at h
        simpa [hi, rawRelationSlotWireInput_length] using h
      have hslotRun := rawRelationSlotStreamRuntimeMachine_run_slot_nonfinal
        (N := N) (n := n) (m := m) (ell := ell) (k := k) hell source slot start hstart
        emitted head tape htapeSlot
      dsimp only at hslotRun
      have hslotRun' :
          TapeConfig.run (rawRelationSlotStreamRuntimeMachine hell) firstSteps
              { tape := tape, head := head,
                state := RawRelationSlotStreamRuntimeState.load
                  (N := N) (n := n) (m := m) (ell := ell) (k := k)
                  start ⟨0, by omega⟩ (fun _ => false) emitted } =
            { tape := tape, head := head + rawRelationSlotWireLength n m ell k,
              state := RawRelationSlotStreamRuntimeState.load
                (N := N) (n := n) (m := m) (ell := ell) (k := k)
                ⟨start.val + 1, by omega⟩ ⟨0, by omega⟩
                (fun _ => false)
                (match rawRelationSlotRuntimeRawWord? buffer with
                | none => emitted
                | some word => insert word emitted) } := by
        simpa [firstSteps, buffer, runtimeSteps] using hslotRun
      have htapeTail : ∀ i, tape (head + rawRelationSlotWireLength n m ell k + i) =
          (rawRelationSlotStreamRuntimeInput source slots).getD i false := by
        intro i
        calc
          tape (head + rawRelationSlotWireLength n m ell k + i) =
              tape (head + (rawRelationSlotWireLength n m ell k + i)) := by
                congr 1
                omega
          _ = (rawRelationSlotStreamRuntimeInput source (slot :: slots)).getD
              (rawRelationSlotWireLength n m ell k + i) false := htape _
          _ = (rawRelationSlotStreamRuntimeInput source slots).getD i false :=
            rawRelationSlotStreamRuntimeInput_tail_getD source slot slots i
      have htailRun := ih
        (start := ⟨start.val + 1, by omega⟩) (hslots := htail)
        (emitted := match rawRelationSlotRuntimeRawWord? buffer with
          | none => emitted
          | some word => insert word emitted)
        (head := head + rawRelationSlotWireLength n m ell k) htapeTail
      have htotal :
          rawRelationSlotStreamRuntimeSegmentSteps hell source (slot :: slots) =
            firstSteps + rawRelationSlotStreamRuntimeSegmentSteps hell source slots := by
        simp [rawRelationSlotStreamRuntimeSegmentSteps, firstSteps, buffer, runtimeSteps]
      rw [htotal, TapeConfig.run_add, hslotRun', htailRun]
      cases hresult : rawRelationSlotRuntimeRawWord? buffer with
      | none =>
          have hresult' :
              rawRelationSlotRuntimeRawWord?
                  (rawRelationSlotWireDecode
                    (fun i : Fin (rawRelationSlotWireLength n m ell k) =>
                      (rawRelationSlotWireInput source slot).getD i.val false)) = none := by
            simpa [buffer] using hresult
          have hresult'' := hresult'
          simp only [List.getD_eq_getElem?_getD] at hresult''
          simp [hresult, rawRelationSlotWireBuffers, List.filterMap_map,
            hresult', hresult'',
            Finset.union_assoc, Finset.union_comm, Finset.union_left_comm,
            Nat.mul_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
          ring
      | some word =>
          have hresult' :
              rawRelationSlotRuntimeRawWord?
                  (rawRelationSlotWireDecode
                    (fun i : Fin (rawRelationSlotWireLength n m ell k) =>
                      (rawRelationSlotWireInput source slot).getD i.val false)) = some word := by
            simpa [buffer] using hresult
          have hresult'' := hresult'
          simp only [List.getD_eq_getElem?_getD] at hresult''
          simp [hresult, rawRelationSlotWireBuffers, List.filterMap_map,
            hresult', hresult'',
            Finset.insert_union, Finset.union_assoc, Finset.union_comm,
            Finset.union_left_comm, Nat.mul_succ, Nat.add_assoc, Nat.add_comm,
            Nat.add_left_comm]
          ring

end
end ComputationalEncoding
end UniqueGames.KMS
