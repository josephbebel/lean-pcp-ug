import PCP.BGHSV05.Spec.ECC
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.ReadInput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Tactic.Step

/-! A one-tape cursor for the evaluator's unary-length frames. -/

namespace PCP.BGHSV05

open Turing Turing.MultiTapeTM

inductive FrameCursorPhase where
  | init | count | read
  deriving DecidableEq

instance : Fintype FrameCursorPhase where
  elems := {.init, .count, .read}
  complete := fun p => by cases p <;> simp

/-- Count the unary header on a work tape and erase one mark per payload bit. The machine emits
one status bit after the payload. A true status leaves the input head at the next frame or
unframed suffix. -/
def frameCursorTable : MultiTapeMachine 1 Bool FrameCursorPhase Empty Id :=
  MultiTapeMachine.ofTr .init fun state input work =>
    match state with
    | .init => ⟨0, fun _ => (some (some false), 1), none, some .count⟩
    | .count =>
      match input with
      | some true => ⟨1, fun _ => (some (some true), 1), none, some .count⟩
      | some false => ⟨1, fun _ => (none, -1), none, some .read⟩
      | none => ⟨0, fun _ => (none, 0), some false, none⟩
    | .read =>
      if work 0 = some false then
        ⟨0, fun _ => (some none, 0), some true, none⟩
      else
        match input with
        | some b => ⟨1, fun _ => (some none, -1), some b, some .read⟩
        | none => ⟨0, fun _ => (none, 0), some false, none⟩

noncomputable def frameCursorTM : MultiTapeTM 1 Bool FrameCursorPhase :=
  frameCursorTable.toTM

def frameCursorCfg {input : List Bool} (q : Option FrameCursorPhase) (j : ℕ)
    (hj : j ≤ input.length) (marks : List Bool) (head : ℤ) (out : List Bool) :
    Cfg 1 Bool FrameCursorPhase input :=
  ⟨q, ⟨1 + j, by omega⟩, fun _ => tapeOfList marks, fun _ => head, out⟩

theorem frameCursor_moveInput {input : List Bool} (j : ℕ) (hj : j < input.length) :
    moveInputPos (⟨1 + j, by omega⟩ : Fin (input.length + 2)) 1 =
      ⟨1 + (j + 1), by omega⟩ :=
  (moveInputPos_pos_of_ne_right _ (by simp; omega)).trans (Fin.ext (by simp; omega))

theorem frameCursor_step_init {input : List Bool} (j : ℕ) (hj : j ≤ input.length)
    (out : List Bool) :
    frameCursorTM.step (frameCursorCfg (.some .init) j hj [] 0 out) =
      frameCursorCfg (.some .count) j hj [false] 1 out := by
  rw [step_of_state rfl]
  have hwrite : Function.update (tapeOfList ([] : List Bool)) 0 (some false) =
      tapeOfList [false] := (tapeOfList_append_single [] false).symm
  tm_step [frameCursorTM, frameCursorTable, MultiTapeMachine.toTM, MultiTapeMachine.ofTr,
    MultiTapeMachine.Action.emptyOracleEquiv_step, frameCursorCfg, hwrite]

theorem frameCursor_step_count {input : List Bool} (j : ℕ) (hj : j < input.length)
    (hb : input[j] = true) (m : ℕ) (out : List Bool) :
    frameCursorTM.step (frameCursorCfg (.some .count) j hj.le
      (false :: List.replicate m true) (m + 1 : ℤ) out) =
      frameCursorCfg (.some .count) (j + 1) hj
        (false :: List.replicate (m + 1) true) (m + 2 : ℤ) out := by
  rw [step_of_state rfl, inputSymbolInner j rfl hj, hb]
  have hwrite := tapeOfList_append_single (false :: List.replicate m true) true
  have hrep : List.replicate m true ++ [true] = List.replicate (m + 1) true := by
    exact (List.replicate_add m 1 true).symm
  simp only [List.cons_append, hrep, List.length_cons, List.length_replicate, Nat.cast_add,
    Nat.cast_one] at hwrite
  tm_step [frameCursorTM, frameCursorTable, MultiTapeMachine.toTM, MultiTapeMachine.ofTr,
    MultiTapeMachine.Action.emptyOracleEquiv_step, frameCursorCfg, frameCursor_moveInput j hj,
    ← hwrite]

theorem frameCursor_step_delimiter {input : List Bool} (j : ℕ) (hj : j < input.length)
    (hb : input[j] = false) (m : ℕ) (out : List Bool) :
    frameCursorTM.step (frameCursorCfg (.some .count) j hj.le
      (false :: List.replicate m true) (m + 1 : ℤ) out) =
      frameCursorCfg (.some .read) (j + 1) hj
        (false :: List.replicate m true) (m : ℤ) out := by
  rw [step_of_state rfl, inputSymbolInner j rfl hj, hb]
  have hhead : (m : ℤ) + 1 + (-1) = (m : ℤ) := by omega
  tm_step [frameCursorTM, frameCursorTable, MultiTapeMachine.toTM, MultiTapeMachine.ofTr,
    MultiTapeMachine.Action.emptyOracleEquiv_step, frameCursorCfg, frameCursor_moveInput j hj,
    hhead]

theorem frameCursor_erase_last (xs : List Bool) (b : Bool) :
    Function.update (tapeOfList (xs ++ [b])) (xs.length : ℤ) none = tapeOfList xs := by
  rw [tapeOfList_append_single, Function.update_idem]
  funext z
  by_cases hz : z = (xs.length : ℤ)
  · subst z
    rw [Function.update_self]
    simp [tapeOfList_ofNat]
  · rw [Function.update_of_ne hz]

theorem frameCursor_step_read {input : List Bool} (j : ℕ) (hj : j < input.length)
    (m : ℕ) (out : List Bool) :
    frameCursorTM.step (frameCursorCfg (.some .read) j hj.le
      (false :: List.replicate (m + 1) true) (m + 1 : ℤ) out) =
      frameCursorCfg (.some .read) (j + 1) hj
        (false :: List.replicate m true) (m : ℤ) (out ++ [input[j]]) := by
  rw [step_of_state rfl, inputSymbolInner j rfl hj]
  have hread : tapeOfList (false :: List.replicate (m + 1) true) ((m : ℤ) + 1) = some true := by
    rw [← Nat.cast_succ, tapeOfList_ofNat]
    simp
  have herase := frameCursor_erase_last (false :: List.replicate m true) true
  have hrep : List.replicate m true ++ [true] = List.replicate (m + 1) true :=
    (List.replicate_add m 1 true).symm
  simp only [List.cons_append, hrep, List.length_cons, List.length_replicate, Nat.cast_add,
    Nat.cast_one] at herase
  have hhead : (m : ℤ) + 1 + (-1) = (m : ℤ) := by omega
  tm_step [frameCursorTM, frameCursorTable, MultiTapeMachine.toTM, MultiTapeMachine.ofTr,
    MultiTapeMachine.Action.emptyOracleEquiv_step, frameCursorCfg, frameCursor_moveInput j hj,
    hread, herase, hhead]

theorem frameCursor_step_finish {input : List Bool} (j : ℕ) (hj : j ≤ input.length)
    (out : List Bool) :
    frameCursorTM.step (frameCursorCfg (.some .read) j hj [false] 0 out) =
      frameCursorCfg none j hj [] 0 (out ++ [true]) := by
  rw [step_of_state rfl]
  have he : Function.update (tapeOfList [false]) 0 none = tapeOfList [] :=
    frameCursor_erase_last [] false
  tm_step [frameCursorTM, frameCursorTable, MultiTapeMachine.toTM, MultiTapeMachine.ofTr,
    MultiTapeMachine.Action.emptyOracleEquiv_step, frameCursorCfg, tapeOfList_zero, he]

theorem frameCursor_step_count_end (input : List Bool) (m : ℕ) (out : List Bool) :
    frameCursorTM.step (frameCursorCfg (input := input) (.some .count) input.length le_rfl
      (false :: List.replicate m true) (m + 1 : ℤ) out) =
      frameCursorCfg none input.length le_rfl (false :: List.replicate m true)
        (m + 1 : ℤ) (out ++ [false]) := by
  rw [step_of_state rfl, inputSymbol_eq_none_of_boundary (.inr (by simp [frameCursorCfg]; omega))]
  tm_step [frameCursorTM, frameCursorTable, MultiTapeMachine.toTM, MultiTapeMachine.ofTr,
    MultiTapeMachine.Action.emptyOracleEquiv_step, frameCursorCfg]

theorem frameCursor_step_read_end (input : List Bool) (m : ℕ) (out : List Bool) :
    frameCursorTM.step (frameCursorCfg (input := input) (.some .read) input.length le_rfl
      (false :: List.replicate (m + 1) true) (m + 1 : ℤ) out) =
      frameCursorCfg none input.length le_rfl (false :: List.replicate (m + 1) true)
        (m + 1 : ℤ) (out ++ [false]) := by
  rw [step_of_state rfl, inputSymbol_eq_none_of_boundary (.inr (by simp [frameCursorCfg]; omega))]
  have hread : tapeOfList (false :: List.replicate (m + 1) true) ((m : ℤ) + 1) = some true := by
    rw [← Nat.cast_succ, tapeOfList_ofNat]
    simp
  tm_step [frameCursorTM, frameCursorTable, MultiTapeMachine.toTM, MultiTapeMachine.ofTr,
    MultiTapeMachine.Action.emptyOracleEquiv_step, frameCursorCfg, hread]

theorem frameCursor_run_count {input : List Bool} (n : ℕ) (rest : List Bool)
    (j m : ℕ) (hj : j ≤ input.length) (out : List Bool)
    (h : input.drop j = List.replicate n true ++ rest) :
    ∃ hj' : j + n ≤ input.length,
      frameCursorTM.runFrom (frameCursorCfg (.some .count) j hj
        (false :: List.replicate m true) (m + 1 : ℤ) out) n =
      frameCursorCfg (.some .count) (j + n) hj'
        (false :: List.replicate (m + n) true) (↑(m + n) + 1 : ℤ) out := by
  induction n generalizing j m with
  | zero => exact ⟨hj, by rfl⟩
  | succ n ih =>
    have hj₁ : j < input.length := by
      have hl := congrArg List.length h
      simp at hl
      omega
    have hd := List.drop_eq_getElem_cons hj₁
    rw [h, List.replicate_succ, List.cons_append] at hd
    obtain ⟨hb, hrest⟩ := List.cons_eq_cons.mp hd
    obtain ⟨hj₂, hr⟩ := ih (j + 1) (m + 1) hj₁ hrest.symm
    refine ⟨by omega, ?_⟩
    have hstep : frameCursorTM.runFrom (frameCursorCfg (.some .count) j hj
        (false :: List.replicate m true) (m + 1 : ℤ) out) (n + 1) =
      frameCursorTM.runFrom ((frameCursorTM.step (frameCursorCfg (.some .count) j hj
        (false :: List.replicate m true) (m + 1 : ℤ) out))) n := by
      simpa only [Nat.add_comm 1 n, runFrom_one] using
        (runFrom_add (tm := frameCursorTM) (frameCursorCfg (.some .count) j hj
          (false :: List.replicate m true) (m + 1 : ℤ) out) 1 n)
    rw [hstep,
      frameCursor_step_count j hj₁ hb.symm m out]
    have he : (m : ℤ) + 2 = (↑(m + 1) : ℤ) + 1 := by push_cast; omega
    rw [he, hr]
    have hj' : j + 1 + n = j + (1 + n) := by omega
    have hm' : m + 1 + n = m + (1 + n) := by omega
    simp only [frameCursorCfg, hj', hm', Nat.add_comm 1 n]

theorem frameCursor_run_read_remaining {input : List Bool} (payload suffix : List Bool) (r : ℕ)
    (j : ℕ) (hj : j ≤ input.length) (out : List Bool)
    (h : input.drop j = payload ++ suffix) :
    ∃ hj' : j + payload.length ≤ input.length,
      frameCursorTM.runFrom (frameCursorCfg (.some .read) j hj
        (false :: List.replicate (payload.length + r) true) (↑(payload.length + r) : ℤ) out)
        payload.length =
      frameCursorCfg (.some .read) (j + payload.length) hj'
        (false :: List.replicate r true) r (out ++ payload) := by
  induction payload generalizing j out with
  | nil => exact ⟨hj, by simp only [List.length_nil, Nat.zero_add, List.append_nil]; rfl⟩
  | cons b bs ih =>
    have hj₁ : j < input.length := by
      have hl := congrArg List.length h
      simp at hl
      omega
    have hd := List.drop_eq_getElem_cons hj₁
    rw [h, List.cons_append] at hd
    obtain ⟨hb, hrest⟩ := List.cons_eq_cons.mp hd
    obtain ⟨hj₂, hr⟩ := ih (j + 1) hj₁ (out ++ [input[j]]) hrest.symm
    refine ⟨by simp; omega, ?_⟩
    simp only [List.length_cons]
    have hmarks : bs.length + 1 + r = (bs.length + r) + 1 := by omega
    rw [hmarks, Nat.cast_add, Nat.cast_one]
    have hstep : frameCursorTM.runFrom (frameCursorCfg (.some .read) j hj
        (false :: List.replicate (bs.length + r + 1) true) (↑(bs.length + r) + 1 : ℤ) out)
        (bs.length + 1) =
      frameCursorTM.runFrom (frameCursorTM.step (frameCursorCfg (.some .read) j hj
        (false :: List.replicate (bs.length + r + 1) true) (↑(bs.length + r) + 1 : ℤ) out)) bs.length := by
      simpa only [Nat.add_comm 1 bs.length, runFrom_one] using
        (runFrom_add (tm := frameCursorTM) (frameCursorCfg (.some .read) j hj
          (false :: List.replicate (bs.length + r + 1) true) (↑(bs.length + r) + 1 : ℤ) out) 1 bs.length)
    rw [hstep, frameCursor_step_read j hj₁, hr]
    have hj' : j + 1 + bs.length = j + (bs.length + 1) := by omega
    simp only [frameCursorCfg, hj', ← hb, List.append_assoc, List.singleton_append]

theorem frameCursor_run_read {input : List Bool} (payload suffix : List Bool)
    (j : ℕ) (hj : j ≤ input.length) (out : List Bool)
    (h : input.drop j = payload ++ suffix) :
    ∃ hj' : j + payload.length ≤ input.length,
      frameCursorTM.runFrom (frameCursorCfg (.some .read) j hj
        (false :: List.replicate payload.length true) (payload.length : ℤ) out) payload.length =
      frameCursorCfg (.some .read) (j + payload.length) hj' [false] 0 (out ++ payload) :=
  frameCursor_run_read_remaining payload suffix 0 j hj out h

/-- A complete unary-length frame takes exactly two steps per payload bit and three control
steps. The cursor stops at the first bit of the unconsumed suffix, and the work tape is blank. -/
theorem frameCursor_run_frame {input : List Bool} (payload suffix : List Bool)
    (j : ℕ) (hj : j ≤ input.length) (out : List Bool)
    (h : input.drop j = bghsv2Frame payload ++ suffix) :
    ∃ hj' : j + 2 * payload.length + 1 ≤ input.length,
      frameCursorTM.runFrom (frameCursorCfg (.some .init) j hj [] 0 out)
          (2 * payload.length + 3) =
        frameCursorCfg none (j + 2 * payload.length + 1) hj' [] 0 (out ++ payload ++ [true]) := by
  let n := payload.length
  have hheader : input.drop j = List.replicate n true ++ false :: (payload ++ suffix) := by
    simpa [n, bghsv2Frame, bghsv2UnaryNat, List.append_assoc] using h
  obtain ⟨hcnt, hrun⟩ := frameCursor_run_count n (false :: (payload ++ suffix)) j 0 hj out hheader
  have hd : input.drop (j + n) = false :: (payload ++ suffix) := by
    rw [← List.drop_drop, hheader]
    simpa only [List.length_replicate] using
      (List.drop_left (l₁ := List.replicate n true) (l₂ := false :: (payload ++ suffix)))
  have hj₁ : j + n < input.length := by
    have hl := congrArg List.length hd
    simp at hl
    omega
  obtain ⟨hb, hp⟩ := List.cons_eq_cons.mp ((List.drop_eq_getElem_cons hj₁).symm.trans hd)
  obtain ⟨hread, hr⟩ := frameCursor_run_read payload suffix (j + n + 1) hj₁ out hp
  have hpos : j + n + 1 + payload.length = j + 2 * payload.length + 1 := by dsimp [n]; omega
  refine ⟨hpos ▸ hread, ?_⟩
  rw [show 2 * payload.length + 3 = (1 + n) + 1 + payload.length + 1 by dsimp [n]; omega,
    runFrom_succ, runFrom_add _ ((1 + n) + 1), runFrom_succ, runFrom_add _ 1,
    runFrom_one, frameCursor_step_init, show (1 : ℤ) = (↑(0 : ℕ) + 1 : ℤ) from rfl]
  simp only [Nat.zero_add, List.replicate_zero] at hrun
  rw [hrun, frameCursor_step_delimiter (j + n) hj₁ hb, hr, frameCursor_step_finish]
  simp only [frameCursorCfg, hpos]

theorem frameCursor_unary_none (bits : List Bool) (h : bghsv2DecodeUnary bits = none) :
    bits = List.replicate bits.length true := by
  induction bits with
  | nil => rfl
  | cons b bits ih =>
    cases b
    · simp [bghsv2DecodeUnary] at h
    · have ht : bghsv2DecodeUnary bits = none := by
        cases he : bghsv2DecodeUnary bits <;> simp [bghsv2DecodeUnary, he] at h ⊢
      simp only [List.length_cons, List.replicate_succ, List.cons.injEq, true_and]
      exact ih ht

/-- On a malformed frame, emit a false status at the end of the input. A missing delimiter emits
only the status, and a truncated payload emits its available prefix before the status. -/
theorem frameCursor_run_malformed {input : List Bool} (j : ℕ) (hj : j ≤ input.length)
    (out : List Bool) (h : bghsv2DecodeFrame (input.drop j) = none) :
    ∃ (steps : ℕ) (marks : List Bool) (head : ℤ) (available : List Bool),
      steps ≤ input.length - j + 2 ∧
      frameCursorTM.runFrom (frameCursorCfg (.some .init) j hj [] 0 out) steps =
        frameCursorCfg none input.length le_rfl marks head (out ++ available ++ [false]) := by
  cases hd : bghsv2DecodeUnary (input.drop j) with
  | none =>
    let n := input.length - j
    have hw : input.drop j = List.replicate n true ++ [] := by
      simpa [n] using frameCursor_unary_none _ hd
    obtain ⟨hcnt, hc⟩ := frameCursor_run_count n [] j 0 hj out hw
    have hpos : j + n = input.length := by dsimp [n]; omega
    simp only [List.replicate_zero, Nat.cast_zero, zero_add] at hc
    have hcfg : frameCursorCfg (.some .count) (j + n) hcnt
        (false :: List.replicate n true) (↑n + 1 : ℤ) out =
      frameCursorCfg (input := input) (.some .count) input.length le_rfl
        (false :: List.replicate n true) (↑n + 1 : ℤ) out := by simp only [frameCursorCfg, hpos]
    refine ⟨1 + n + 1, false :: List.replicate n true, ↑n + 1, [], by dsimp [n]; omega, ?_⟩
    rw [runFrom_succ, runFrom_add, runFrom_one, frameCursor_step_init, hc, hcfg,
      frameCursor_step_count_end]
    simp only [List.append_nil]
  | some fields =>
    obtain ⟨n, rest⟩ := fields
    have hshort : rest.length < n := by
      by_contra hn
      have hn' : n ≤ rest.length := by omega
      simp [bghsv2DecodeFrame, hd, hn'] at h
    have hw : input.drop j = List.replicate n true ++ false :: rest := by
      simpa [bghsv2UnaryNat, List.append_assoc] using bghsv2DecodeUnary_eq_some_iff.mp hd
    have hlen := congrArg List.length hw
    simp only [List.length_drop, List.length_append, List.length_replicate,
      List.length_cons] at hlen
    obtain ⟨hcnt, hc⟩ := frameCursor_run_count n (false :: rest) j 0 hj out hw
    have hdrop : input.drop (j + n) = false :: rest := by
      rw [← List.drop_drop, hw]
      simpa only [List.length_replicate] using
        (List.drop_left (l₁ := List.replicate n true) (l₂ := false :: rest))
    have hj₁ : j + n < input.length := by omega
    obtain ⟨hb, hr⟩ := List.cons_eq_cons.mp ((List.drop_eq_getElem_cons hj₁).symm.trans hdrop)
    let r := n - rest.length - 1
    have hmarks : rest.length + (r + 1) = n := by dsimp [r]; omega
    obtain ⟨hread, hrun⟩ := frameCursor_run_read_remaining rest [] (r + 1)
      (j + n + 1) hj₁ out (by simpa using hr)
    simp only [hmarks, Nat.cast_add, Nat.cast_one] at hrun
    have hpos : j + n + 1 + rest.length = input.length := by omega
    have hcfg : frameCursorCfg (.some .read) (j + n + 1 + rest.length) hread
        (false :: List.replicate (r + 1) true) (↑r + 1 : ℤ) (out ++ rest) =
      frameCursorCfg (input := input) (.some .read) input.length le_rfl
        (false :: List.replicate (r + 1) true) (↑r + 1 : ℤ) (out ++ rest) := by
      simp only [frameCursorCfg, hpos]
    simp only [List.replicate_zero, Nat.cast_zero, zero_add] at hc
    refine ⟨(1 + n) + 1 + rest.length + 1, false :: List.replicate (r + 1) true, ↑r + 1,
      rest, by omega, ?_⟩
    rw [runFrom_succ, runFrom_add _ ((1 + n) + 1), runFrom_succ, runFrom_add _ 1,
      runFrom_one, frameCursor_step_init, hc, frameCursor_step_delimiter (j + n) hj₁ hb]
    rw [hrun, hcfg, frameCursor_step_read_end]

/-- A successful semantic parse is realized by the native cursor, with precisely its returned
suffix still unread. -/
theorem frameCursor_decodeFrame {input payload suffix : List Bool} (j : ℕ)
    (hj : j ≤ input.length) (out : List Bool)
    (h : bghsv2DecodeFrame (input.drop j) = some (payload, suffix)) :
    let endPos := j + 2 * payload.length + 1
    ∃ hEnd : endPos ≤ input.length,
      input.drop endPos = suffix ∧
      frameCursorTM.runFrom (frameCursorCfg (.some .init) j hj [] 0 out)
          (2 * payload.length + 3) =
        frameCursorCfg none endPos hEnd [] 0 (out ++ payload ++ [true]) := by
  have hraw := bghsv2DecodeFrame_eq_some_iff.mp h
  obtain ⟨hEnd, hrun⟩ := frameCursor_run_frame payload suffix j hj out hraw
  refine ⟨hEnd, ?_, hrun⟩
  have hlen : (bghsv2Frame payload).length = 2 * payload.length + 1 := by
    simp [bghsv2Frame, bghsv2UnaryNat]
    omega
  change input.drop (j + 2 * payload.length + 1) = suffix
  rw [Nat.add_assoc, ← hlen, ← List.drop_drop, hraw]
  exact List.drop_left

/-- A successful frame read can be used as a cursor-preserving stage in a composition.
Its time and workspace are bounded solely by the current payload. -/
theorem transformsTapesAt_frameCursor (payload : List Bool) :
    TransformsTapesAt frameCursorTM
      (fun input p ws => ∃ (j : ℕ) (suffix : List Bool),
        p.val = j + 1 ∧ ws = (fun _ => []) ∧ input.drop j = bghsv2Frame payload ++ suffix)
      (fun _ p _ p' ws' emitted =>
        p'.val = p.val + 2 * payload.length + 1 ∧ ws' = (fun _ => []) ∧
        emitted = payload ++ [true])
      (2 * payload.length + 3) (2 * payload.length + 4) := by
  intro input p ws out hp
  obtain ⟨j, rest, hj, rfl, hraw⟩ := hp
  have hj' : j ≤ input.length := by have := p.isLt; omega
  obtain ⟨hk, hrun⟩ := frameCursor_run_frame payload rest j hj' out hraw
  let p' : Fin (input.length + 2) := ⟨1 + (j + 2 * payload.length + 1), by omega⟩
  have hp' : p = (⟨1 + j, by omega⟩ : Fin (input.length + 2)) :=
    Fin.ext (show p.val = 1 + j by omega)
  have hq : frameCursorTM.q₀ = .init := rfl
  refine ⟨p', fun _ => [], payload ++ [true], ?_, ⟨by dsimp [p']; omega, rfl, rfl⟩, ?_⟩
  · rw [hp']
    simpa only [wordsCfgAt, frameCursorCfg, p', List.append_assoc, List.length_nil, Nat.cast_zero, hq]
      using hrun
  · have hsp := (MultiTapeNTM.RunPath.ofDeterministic frameCursorTM
      (wordsCfgAt input p (some frameCursorTM.q₀) (fun _ => []) out)
      (2 * payload.length + 3)).space_le_mul_time_add_one
    change _ ≤ 1 * ((2 * payload.length + 3) + 1) at hsp
    simpa only [Nat.one_mul, Nat.add_assoc] using hsp

end PCP.BGHSV05
