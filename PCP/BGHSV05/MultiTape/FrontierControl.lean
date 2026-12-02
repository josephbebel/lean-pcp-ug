import PCP.BGHSV05.MultiTape.CSP
import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
import Cslib.Computability.Machines.Turing.MultiTape.TapeLemmas

/-!
# Frontier control in the finite multi-tape window

The input gets a synchronized boundary-marker track to reproduce Frontier's clamped input
head. Each work tape occupies one window track. A finite summary of the append-only output
distinguishes acceptance from every other halted verdict.
-/

namespace PCP.BGHSV05

open Turing

/-- The only output words relevant to acceptance are the empty word and `[true]`. -/
inductive FrontierVerdict where
  | empty
  | accept
  | other
  deriving DecidableEq

instance : Fintype FrontierVerdict where
  elems := {.empty, .accept, .other}
  complete x := by cases x <;> simp

def FrontierVerdict.ofWord : List Bool → FrontierVerdict
  | [] => .empty
  | [true] => .accept
  | _ => .other

def FrontierVerdict.emit : FrontierVerdict → Option Bool → FrontierVerdict
  | s, none => s
  | .empty, some true => .accept
  | _, some _ => .other

@[simp] theorem FrontierVerdict.ofWord_emit (w : List Bool) (bit : Option Bool) :
    FrontierVerdict.ofWord (w ++ bit.toList) =
      (FrontierVerdict.ofWord w).emit bit := by
  cases bit with
  | none => simp [FrontierVerdict.emit]
  | some b =>
    cases w with
    | nil => cases b <;> rfl
    | cons a rest =>
      cases rest with
      | nil => cases a <;> cases b <;> rfl
      | cons c rest => cases a <;> cases b <;> rfl

@[simp] theorem FrontierVerdict.ofWord_eq_accept (w : List Bool) :
    FrontierVerdict.ofWord w = .accept ↔ w = [true] := by
  cases w with
  | nil => simp [FrontierVerdict.ofWord]
  | cons b rest =>
    cases rest with
    | nil => cases b <;> simp [FrontierVerdict.ofWord]
    | cons c rest => cases b <;> simp [FrontierVerdict.ofWord]

/-- Window directions corresponding to Frontier's signed moves. -/
def frontierDir : SignType → TMDir
  | .neg => .left
  | .zero => .stay
  | .pos => .right

@[simp] theorem frontierDir_toInt (d : SignType) : (frontierDir d).toInt = (d.cast : ℤ) := by
  cases d <;> rfl

/-- The marker track holds `false` at the left input boundary and `true` at the right. -/
def frontierInputDir (marker : Option Bool) (d : SignType) : TMDir :=
  match marker, d with
  | some false, .neg => .stay
  | some true, .pos => .stay
  | _, d => frontierDir d

def frontierInputMarker (n : ℕ) (pos : ℤ) : Option Bool :=
  if pos = 0 then some false else if pos = (n : ℤ) + 1 then some true else none

theorem frontierInputDir_moveInputPos {n : ℕ} (p : Fin (n + 2)) (d : SignType) :
    ((moveInputPos p d).val : ℤ) =
      (p.val : ℤ) + (frontierInputDir (frontierInputMarker n p.val) d).toInt := by
  rw [val_moveInputPos_eq]
  have hp : (p.val : ℤ) ≤ (n : ℤ) + 1 := by have := p.isLt; omega
  by_cases hleft : (p.val : ℤ) = 0
  · rw [frontierInputMarker, ite_eq_left hleft]
    cases d <;> simp [frontierInputDir, frontierDir, TMDir.toInt, SignType.cast] <;> omega
  · rw [frontierInputMarker, ite_eq_right hleft]
    by_cases hright : (p.val : ℤ) = (n : ℤ) + 1
    · rw [ite_eq_left hright]
      cases d <;> simp [frontierInputDir, frontierDir, TMDir.toInt, SignType.cast] <;> omega
    · rw [ite_eq_right hright]
      cases d <;> simp [frontierInputDir, frontierDir, TMDir.toInt, SignType.cast] <;> omega

/-- The first two tracks are the input and its boundary markers. -/
def frontierTracks {α : Type*} {k : ℕ} (input marker : α) (work : Fin k → α) :
    Fin (k + 2) → α :=
  Fin.cons input (Fin.cons marker work)

@[simp] theorem frontierTracks_input {α : Type*} {k : ℕ}
    (input marker : α) (work : Fin k → α) :
    frontierTracks input marker work 0 = input := rfl

@[simp] theorem frontierTracks_marker {α : Type*} {k : ℕ}
    (input marker : α) (work : Fin k → α) :
    frontierTracks input marker work 1 = marker := rfl

@[simp] theorem frontierTracks_work {α : Type*} {k : ℕ}
    (input marker : α) (work : Fin k → α) (i : Fin k) :
    frontierTracks input marker work i.succ.succ = work i := rfl

/-- The boot marks the left boundary, finds the right boundary, and rewinds. -/
inductive FrontierWindowBoot where
  | markLeft
  | seekEnd
  | rewind
  deriving DecidableEq

instance : Fintype FrontierWindowBoot where
  elems := {.markLeft, .seekEnd, .rewind}
  complete x := by cases x <;> simp

abbrev FrontierWindowState (State : Type) :=
  FrontierWindowBoot ⊕ (Option State × FrontierVerdict)

/-- The boot moves the input pair together while leaving work tapes in place. -/
def frontierBootWrites {k : ℕ} (read : Fin (k + 2) → TapeAlphabet)
    (marker : Option Bool) (dir : TMDir) : Fin (k + 2) → TapeAlphabet × TMDir :=
  frontierTracks (read 0, dir) (marker, dir) (fun i => (read i.succ.succ, .stay))

/-- Translate the deterministic Frontier machine into the window's track operations. -/
noncomputable def frontierWindowMachine {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State) :
    MultiTuringMachine TapeAlphabet (FrontierWindowState State) (k + 2) where
  δ state read :=
    match state with
    | .inl .markLeft => (.inl .seekEnd, frontierBootWrites read (some false) .right)
    | .inl .seekEnd =>
      if (read 0).isSome then (.inl .seekEnd, frontierBootWrites read (read 1) .right)
      else (.inl .rewind, frontierBootWrites read (some true) .left)
    | .inl .rewind =>
      if read 1 = some false then
        (.inr (some tm.q₀, .empty), frontierBootWrites read (read 1) .right)
      else (.inl .rewind, frontierBootWrites read (read 1) .left)
    | .inr (none, verdict) => (.inr (none, verdict), fun j => (read j, .stay))
    | .inr (some q, verdict) =>
      let action := tm.tr q (read 0) (fun i => read i.succ.succ)
      let dir := frontierInputDir (read 1) action.inputTape
      (.inr (action.state, verdict.emit action.output),
        frontierTracks (read 0, dir) (read 1, dir)
          (fun i => ((action.workTapes i).1.getD (read i.succ.succ),
            frontierDir (action.workTapes i).2)))

noncomputable def frontierBHMachine {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State) :
    MultiBHMachine (FrontierWindowState State) (k + 2) where
  M := frontierWindowMachine tm
  qStart := .inl .markLeft
  qAccept := .inr (none, .accept)

section Running

variable {k : ℕ} {State : Type} {input : List Bool}

/-- The symbol at a position relative to the left input boundary. -/
def frontierInputAt (input : List Bool) (pos : ℤ) : Option Bool :=
  if 0 < pos then input[pos.toNat - 1]? else none

theorem frontierInputAt_atHead (cfg : Cfg k Bool State input) :
    frontierInputAt input cfg.inputPos.val = cfg.inputSymbol := by
  by_cases hleft : cfg.inputPos.val = 0
  · rw [frontierInputAt, hleft, inputSymbol_eq_none_of_boundary (.inl hleft)]
    simp
  · by_cases hright : cfg.inputPos.val = input.length + 1
    · rw [frontierInputAt, hright, inputSymbol_eq_none_of_boundary (.inr hright)]
      simp
    · have hi : cfg.inputPos.val - 1 < input.length := by
        have := cfg.inputPos.isLt
        omega
      rw [inputSymbolInner (cfg.inputPos.val - 1) (by omega) hi]
      simp [frontierInputAt, Nat.pos_of_ne_zero hleft, List.getElem?_eq_getElem hi]

/-- Embed the native head positions in window coordinates. -/
def frontierHeads (cfg : Cfg k Bool State input) (origin : ℤ) : Fin (k + 2) → ℤ :=
  frontierTracks (origin + cfg.inputPos.val) (origin + cfg.inputPos.val)
    (fun i => origin + cfg.workTapePos i)

/-- The tape symbols shared by all running-state encodings. -/
def frontierContents (cfg : Cfg k Bool State input) (origin cell : ℤ) :
    Fin (k + 2) → TapeAlphabet :=
  frontierTracks (frontierInputAt input (cell - origin))
    (frontierInputMarker input.length (cell - origin))
    (fun i => cfg.workTapes i (cell - origin))

def frontierRunningState (cfg : Cfg k Bool State input) : FrontierWindowState State :=
  .inr (cfg.state, FrontierVerdict.ofWord cfg.output)

/-- A running Frontier configuration in an arbitrary finite window. -/
def frontierWindow (cfg : Cfg k Bool State input) (origin : ℤ) (L : ℕ) :
    MultiTMConfig TapeAlphabet (FrontierWindowState State) (k + 2) L :=
  fun cell track => (frontierContents cfg origin cell track,
    if (cell : ℤ) = frontierHeads cfg origin track then some (frontierRunningState cfg) else none)

def frontierHeadsIn (cfg : Cfg k Bool State input) (origin : ℤ) (L : ℕ) : Prop :=
  ∀ track, 0 ≤ frontierHeads cfg origin track ∧ frontierHeads cfg origin track < (L : ℤ)

def frontierHeadIndex {cfg : Cfg k Bool State input} {origin : ℤ} {L : ℕ}
    (h : frontierHeadsIn cfg origin L) (track : Fin (k + 2)) : Fin L :=
  ⟨(frontierHeads cfg origin track).toNat, by have := h track; omega⟩

@[simp] theorem frontierHeadIndex_cast {cfg : Cfg k Bool State input} {origin : ℤ} {L : ℕ}
    (h : frontierHeadsIn cfg origin L) (track : Fin (k + 2)) :
    (frontierHeadIndex h track : ℤ) = frontierHeads cfg origin track :=
  Int.toNat_of_nonneg (h track).1

theorem frontierWindow_valid {cfg : Cfg k Bool State input} {origin : ℤ} {L : ℕ}
    (h : frontierHeadsIn cfg origin L) : MultiValid (frontierWindow cfg origin L) := by
  refine ⟨frontierRunningState cfg, frontierHeadIndex h, ?_, ?_⟩
  · intro j
    simp [frontierWindow]
  · intro j cell hcell
    have hneq : (cell : ℤ) ≠ frontierHeads cfg origin j := by
      intro he
      apply hcell
      apply Fin.ext
      have := frontierHeadIndex_cast h j
      omega
    simp [frontierWindow, hneq]

theorem frontierContents_inputHead (cfg : Cfg k Bool State input) (origin : ℤ) :
    frontierContents cfg origin (frontierHeads cfg origin 0) 0 = cfg.inputSymbol := by
  simp [frontierContents, frontierHeads, frontierInputAt_atHead]

theorem frontierContents_markerHead (cfg : Cfg k Bool State input) (origin : ℤ) :
    frontierContents cfg origin (frontierHeads cfg origin 1) 1 =
      frontierInputMarker input.length cfg.inputPos.val := by
  simp [frontierContents, frontierHeads]

theorem frontierContents_workHead (cfg : Cfg k Bool State input) (origin : ℤ) (i : Fin k) :
    frontierContents cfg origin (frontierHeads cfg origin i.succ.succ) i.succ.succ =
      cfg.workTapeSymbols i := by
  simp [frontierContents, frontierHeads, Cfg.workTapeSymbols]

/-- The transition recovers each symbol observed by Frontier from its associated track. -/
theorem frontierWindowMachine_live
    (tm : MultiTapeTM k Bool State) (cfg : Cfg k Bool State input)
    (origin : ℤ) {q : State} (hq : cfg.state = some q) :
    let action := tm.tr q cfg.inputSymbol cfg.workTapeSymbols
    let dir := frontierInputDir (frontierInputMarker input.length cfg.inputPos.val) action.inputTape
    (frontierWindowMachine tm).δ (frontierRunningState cfg)
      (fun j => frontierContents cfg origin (frontierHeads cfg origin j) j) =
      (frontierRunningState (action.apply cfg),
        frontierTracks (cfg.inputSymbol, dir)
          (frontierInputMarker input.length cfg.inputPos.val, dir)
          (fun i => ((action.workTapes i).1.getD (cfg.workTapeSymbols i),
            frontierDir (action.workTapes i).2))) := by
  simp [frontierWindowMachine, frontierRunningState, hq, Action.apply_output,
    frontierContents_inputHead, frontierContents_markerHead, frontierContents_workHead]

/-- A corresponding native step gives the new head positions and updates precisely the cells
under the old heads. This statement works at any window origin without endpoint assumptions. -/
theorem frontierWindowMachine_step
    (tm : MultiTapeTM k Bool State) (cfg : Cfg k Bool State input) (origin : ℤ) :
    let next := tm.step cfg
    let out := (frontierWindowMachine tm).δ (frontierRunningState cfg)
      (fun j => frontierContents cfg origin (frontierHeads cfg origin j) j)
    out.1 = frontierRunningState next ∧
      (∀ j, frontierHeads next origin j =
        frontierHeads cfg origin j + (out.2 j).2.toInt) ∧
      (∀ cell j, frontierContents next origin cell j =
        if cell = frontierHeads cfg origin j then (out.2 j).1
        else frontierContents cfg origin cell j) := by
  dsimp only
  cases hstate : cfg.state with
  | none =>
    rw [tm.step_of_halt hstate]
    simp [frontierWindowMachine, frontierRunningState, hstate, TMDir.toInt]
    intro cell j h
    rw [h]
  | some q =>
    rw [tm.step_of_state hstate, frontierWindowMachine_live tm cfg origin hstate]
    let action := tm.tr q cfg.inputSymbol cfg.workTapeSymbols
    let dir := frontierInputDir (frontierInputMarker input.length cfg.inputPos.val) action.inputTape
    refine ⟨rfl, ?_, ?_⟩
    · have hinput : origin + ((action.apply cfg).inputPos.val : ℤ) =
          origin + (cfg.inputPos.val : ℤ) + dir.toInt := by
        rw [Action.apply_inputPos, frontierInputDir_moveInputPos]
        dsimp only [dir]
        omega
      intro j
      refine Fin.cases ?_ (fun t => Fin.cases ?_ (fun i => ?_) t) j
      · exact hinput
      · exact hinput
      · simp [frontierHeads, Action.apply_workTapePos, add_assoc]
    · intro cell j
      refine Fin.cases ?_ (fun t => Fin.cases ?_ (fun i => ?_) t) j
      · change frontierInputAt input (cell - origin) =
          if cell = origin + cfg.inputPos.val then cfg.inputSymbol
          else frontierInputAt input (cell - origin)
        split
        · next he => simpa [he] using frontierInputAt_atHead cfg
        · rfl
      · change frontierInputMarker input.length (cell - origin) =
          if cell = origin + cfg.inputPos.val then frontierInputMarker input.length cfg.inputPos.val
          else frontierInputMarker input.length (cell - origin)
        split
        · next he => simp [he]
        · rfl
      · change (action.apply cfg).workTapes i (cell - origin) =
          if cell = origin + cfg.workTapePos i then (action.workTapes i).1.getD (cfg.workTapeSymbols i)
          else cfg.workTapes i (cell - origin)
        by_cases he : cell = origin + cfg.workTapePos i
        · cases hw : (action.workTapes i).1 <;>
            simp [Action.apply, hw, he, Cfg.workTapeSymbols]
        · have hne : cell - origin ≠ cfg.workTapePos i := by omega
          cases hw : (action.workTapes i).1 <;> simp [Action.apply, hw, he, hne]

/-- A native step whose old and new heads fit in the window is exactly one window transition. -/
theorem frontierWindow_successor
    (tm : MultiTapeTM k Bool State) (cfg : Cfg k Bool State input) (origin : ℤ) (L : ℕ)
    (hOld : frontierHeadsIn cfg origin L) (hNew : frontierHeadsIn (tm.step cfg) origin L) :
    MultiIsSuccessor (frontierWindowMachine tm) (frontierWindow cfg origin L)
      (frontierWindow (tm.step cfg) origin L) := by
  obtain ⟨hs, hh, ht⟩ := frontierWindowMachine_step tm cfg origin
  refine ⟨frontierRunningState cfg, frontierHeadIndex hOld, ?_, ?_,
    frontierRunningState (tm.step cfg), frontierHeadIndex hNew, ?_, ?_, ?_⟩
  · intro j
    simp [frontierWindow]
  · intro j cell hcell
    have hneq : (cell : ℤ) ≠ frontierHeads cfg origin j := by
      intro he
      apply hcell
      apply Fin.ext
      have := frontierHeadIndex_cast hOld j
      omega
    simp [frontierWindow, hneq]
  · simpa [frontierWindow] using hs.symm
  · intro j
    simpa [frontierWindow] using hh j
  · intro cell j
    have he : cell = frontierHeadIndex hOld j ↔
        (cell : ℤ) = frontierHeads cfg origin j := by
      constructor
      · intro hcell
        simp [hcell]
      · intro hcell
        apply Fin.ext
        have := frontierHeadIndex_cast hOld j
        omega
    simpa [frontierWindow, he] using ht (cell : ℤ) j

/-- Every prefix of a Frontier run whose heads stay in bounds has an exact window run. -/
theorem frontierWindow_run
    (tm : MultiTapeTM k Bool State) (cfg : Cfg k Bool State input) (origin : ℤ) (L t : ℕ)
    (hfit : ∀ n ≤ t, frontierHeadsIn (tm.runFrom cfg n) origin L) :
    MultiIsNthSuccessor (frontierWindowMachine tm) t (frontierWindow cfg origin L)
      (frontierWindow (tm.runFrom cfg t) origin L) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hstep : tm.runFrom cfg (t + 1) = tm.step (tm.runFrom cfg t) :=
      Function.iterate_succ_apply' _ _ _
    refine ⟨frontierWindow (tm.runFrom cfg t) origin L,
      ih (fun n hn => hfit n (hn.trans (Nat.le_succ t))), ?_⟩
    rw [hstep]
    apply frontierWindow_successor tm (tm.runFrom cfg t)
    · exact hfit t (Nat.le_succ t)
    · rw [← hstep]
      exact hfit (t + 1) le_rfl

theorem frontierWorkTapePos_run_bound (tm : MultiTapeTM k Bool State) (t : ℕ) (i : Fin k) :
    |(tm.runFrom (tm.initCfg input) t).workTapePos i| ≤ (t : ℤ) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let old := tm.runFrom (tm.initCfg input) t
    have hstep : tm.toMultiTapeNTM.Step old (tm.step old) := tm.step_iff.mpr rfl
    have hm := abs_le.mp (hstep.workTapePos_le i)
    have ho := abs_le.mp ih
    change |(tm.step^[t + 1] (tm.initCfg input)).workTapePos i| ≤ ((t + 1 : ℕ) : ℤ)
    rw [Function.iterate_succ_apply']
    change |(tm.step old).workTapePos i| ≤ ((t + 1 : ℕ) : ℤ)
    apply abs_le.mpr
    change -(t : ℤ) ≤ old.workTapePos i ∧ old.workTapePos i ≤ (t : ℤ) at ho
    omega

/-- The running machine fits in the paper's finite window for the full two-block budget. -/
theorem frontierHeadsIn_run (tm : MultiTapeTM k Bool State) (width n : ℕ)
    (hwidth : 0 < width) (hinput : input.length < width) (hn : n ≤ 2 * width) :
    frontierHeadsIn (tm.runFrom (tm.initCfg input) n) (2 * (width : ℤ)) (8 * width) := by
  intro j
  let cfg := tm.runFrom (tm.initCfg input) n
  have hpos := cfg.inputPos.isLt
  have hsome : 0 ≤ 2 * (width : ℤ) + (cfg.inputPos.val : ℤ) ∧
      2 * (width : ℤ) + (cfg.inputPos.val : ℤ) < ((8 * width : ℕ) : ℤ) := by omega
  refine Fin.cases ?_ (fun t => Fin.cases ?_ (fun i => ?_) t) j
  · exact hsome
  · exact hsome
  · have hwork := abs_le.mp (frontierWorkTapePos_run_bound (input := input) tm n i)
    change 0 ≤ 2 * (width : ℤ) + cfg.workTapePos i ∧
      2 * (width : ℤ) + cfg.workTapePos i < ((8 * width : ℕ) : ℤ)
    change -(n : ℤ) ≤ cfg.workTapePos i ∧ cfg.workTapePos i ≤ (n : ℤ) at hwork
    omega

/-- After bootstrapping, at most two window blocks suffice to replay the native run exactly. -/
theorem frontierWindow_run_from_init (tm : MultiTapeTM k Bool State) (width t : ℕ)
    (hwidth : 0 < width) (hinput : input.length < width) (ht : t ≤ 2 * width) :
    MultiIsNthSuccessor (frontierWindowMachine tm) t
      (frontierWindow (tm.initCfg input) (2 * (width : ℤ)) (8 * width))
      (frontierWindow (tm.runFrom (tm.initCfg input) t) (2 * (width : ℤ)) (8 * width)) :=
  frontierWindow_run tm (tm.initCfg input) _ _ t fun n hn =>
    frontierHeadsIn_run tm width n hwidth hinput (hn.trans ht)

end Running

section Boot

variable {k : ℕ} {State : Type}

/-- Marker contents during initialization, before one or both input boundaries are written. -/
def frontierBootMarker (n : ℕ) (left right : Bool) (pos : ℤ) : Option Bool :=
  if pos = 0 ∧ left = true then some false
  else if pos = (n : ℤ) + 1 ∧ right = true then some true else none

/-- During boot both input heads are at `pos` and all work heads stay at the origin. -/
def frontierBootHeads (k origin pos : ℕ) : Fin (k + 2) → ℤ :=
  frontierTracks ((origin : ℤ) + pos) ((origin : ℤ) + pos) (fun _ => origin)

def frontierBootSymbols {k : ℕ} (input : List Bool) (origin : ℕ) (left right : Bool)
    (cell : ℤ) : Fin (k + 2) → TapeAlphabet :=
  frontierTracks (frontierInputAt input (cell - origin))
    (frontierBootMarker input.length left right (cell - origin)) (fun _ => none)

def frontierBootWindow (k : ℕ) (input : List Bool) (origin L pos : ℕ) (left right : Bool)
    (state : FrontierWindowState State) :
    MultiTMConfig TapeAlphabet (FrontierWindowState State) (k + 2) L :=
  fun cell track =>
    (frontierBootSymbols (k := k) input origin left right cell track,
      if (cell : ℤ) = frontierBootHeads k origin pos track then some state else none)

theorem frontierBoot_read (k : ℕ) (input : List Bool) (origin pos : ℕ) (left right : Bool) :
    (fun j => frontierBootSymbols (k := k) input origin left right
      (frontierBootHeads k origin pos j) j) =
      frontierTracks (frontierInputAt input pos)
        (frontierBootMarker input.length left right pos) (fun _ => none) := by
  funext j
  refine Fin.cases ?_ (fun t => Fin.cases ?_ (fun i => ?_) t) j
  · simp [frontierBootSymbols, frontierBootHeads]
  · simp [frontierBootSymbols, frontierBootHeads]
  · simp [frontierBootSymbols]

theorem frontierBoot_heads_le (k origin pos : ℕ) (j : Fin (k + 2)) :
    0 ≤ frontierBootHeads k origin pos j ∧
      frontierBootHeads k origin pos j ≤ (origin : ℤ) + pos := by
  refine Fin.cases ?_ (fun t => Fin.cases ?_ (fun i => ?_) t) j <;>
    simp [frontierBootHeads] <;> omega

/-- One boot transition moves the synchronized heads and changes at most the marker under them. -/
theorem frontierBoot_successor
    (tm : MultiTapeTM k Bool State) (input : List Bool) (origin L p q : ℕ)
    (hOld : origin + p < L) (hNew : origin + q < L)
    (left right left' right' : Bool) (fromState toState : FrontierWindowState State)
    (dir : TMDir) (mark : Option Bool)
    (hmove : (q : ℤ) = (p : ℤ) + dir.toInt)
    (hmark : ∀ cell : ℤ, frontierBootMarker input.length left' right' cell =
      if cell = (p : ℤ) then mark else frontierBootMarker input.length left right cell)
    (hδ : let read := frontierTracks (frontierInputAt input p)
            (frontierBootMarker input.length left right p) (fun _ : Fin k => none)
      (frontierWindowMachine tm).δ fromState read =
        (toState, frontierBootWrites read mark dir)) :
    MultiIsSuccessor (frontierWindowMachine tm)
      (frontierBootWindow k input origin L p left right fromState)
      (frontierBootWindow k input origin L q left' right' toState) := by
  let head (r : ℕ) (h : origin + r < L) (j : Fin (k + 2)) : Fin L :=
    ⟨(frontierBootHeads k origin r j).toNat, by
      have := frontierBoot_heads_le k origin r j
      omega⟩
  have hcast (r : ℕ) (h : origin + r < L) (j : Fin (k + 2)) :
      ((head r h j : Fin L) : ℤ) = frontierBootHeads k origin r j :=
    Int.toNat_of_nonneg (frontierBoot_heads_le k origin r j).1
  have hread : (fun j =>
      (frontierBootWindow k input origin L p left right fromState (head p hOld j) j).1) =
      frontierTracks (frontierInputAt input p)
        (frontierBootMarker input.length left right p) (fun _ : Fin k => none) := by
    simpa [frontierBootWindow, hcast] using frontierBoot_read k input origin p left right
  refine ⟨fromState, head p hOld, ?_, ?_, toState, head q hNew, ?_, ?_, ?_⟩
  · intro j
    simp [frontierBootWindow, hcast]
  · intro j cell h
    have hneq : (cell : ℤ) ≠ frontierBootHeads k origin p j := by
      intro he
      apply h
      apply Fin.ext
      have := hcast p hOld j
      omega
    simp [frontierBootWindow, hneq]
  · rw [hread, hδ]
  · intro j
    rw [hread, hδ, hcast q hNew j, hcast p hOld j]
    refine Fin.cases ?_ (fun t => Fin.cases ?_ (fun i => ?_) t) j
    · simp [frontierBootHeads, frontierBootWrites, hmove, add_assoc]
    · simp [frontierBootHeads, frontierBootWrites, hmove, add_assoc]
    · simp [frontierBootHeads, frontierBootWrites, TMDir.toInt]
  · intro cell j
    have hcell : cell = head p hOld j ↔
        (cell : ℤ) = frontierBootHeads k origin p j := by
      constructor
      · intro hc
        simp [hc, hcast]
      · intro hc
        apply Fin.ext
        have := hcast p hOld j
        omega
    rw [hread, hδ]
    simp only [frontierBootWindow, hcast q hNew j, hcell]
    congr 1
    refine Fin.cases ?_ (fun t => Fin.cases ?_ (fun i => ?_) t) j
    · change frontierInputAt input ((cell : ℤ) - origin) =
        if (cell : ℤ) = (origin : ℤ) + p then frontierInputAt input p
        else frontierInputAt input ((cell : ℤ) - origin)
      split
      · next he => simp [he]
      · rfl
    · change frontierBootMarker input.length left' right' ((cell : ℤ) - origin) =
        if (cell : ℤ) = (origin : ℤ) + p then mark
        else frontierBootMarker input.length left right ((cell : ℤ) - origin)
      rw [hmark]
      by_cases he : (cell : ℤ) = (origin : ℤ) + p
      · rw [ite_eq_left he, ite_eq_left (show (cell : ℤ) - origin = (p : ℤ) by omega)]
      · rw [ite_eq_right he, ite_eq_right (show (cell : ℤ) - origin ≠ (p : ℤ) by omega)]
    · simp [frontierBootSymbols, frontierBootHeads, frontierBootWrites]

theorem frontierBoot_markLeft
    (tm : MultiTapeTM k Bool State) (input : List Bool) (origin L : ℕ)
    (hfit : origin + input.length + 1 < L) :
    MultiIsSuccessor (frontierWindowMachine tm)
      (frontierBootWindow k input origin L 0 false false (.inl .markLeft))
      (frontierBootWindow k input origin L 1 true false (.inl .seekEnd)) := by
  refine frontierBoot_successor tm input origin L 0 1 (by omega) (by omega)
    false false true false _ _ .right (some false) (by rfl) ?_ rfl
  intro cell
  by_cases he : cell = 0 <;> simp [frontierBootMarker, he]

theorem frontierBoot_seekStep
    (tm : MultiTapeTM k Bool State) (input : List Bool) (origin L i : ℕ)
    (hfit : origin + input.length + 1 < L) (hi : i < input.length) :
    MultiIsSuccessor (frontierWindowMachine tm)
      (frontierBootWindow k input origin L (i + 1) true false (.inl .seekEnd))
      (frontierBootWindow k input origin L (i + 2) true false (.inl .seekEnd)) := by
  have hnone : frontierBootMarker input.length true false (↑(i + 1) : ℤ) = none := by
    simp [frontierBootMarker]
    omega
  have hread : frontierInputAt input (↑(i + 1) : ℤ) = some input[i] := by
    simp [frontierInputAt, List.getElem?_eq_getElem hi]
  refine frontierBoot_successor tm input origin L (i + 1) (i + 2) (by omega) (by omega)
    true false true false _ _ .right none (by simp [TMDir.toInt]; ring) ?_ ?_
  · intro cell
    split
    · next he => rw [he, hnone]
    · rfl
  · simp only [frontierWindowMachine, frontierTracks_input, frontierTracks_marker,
      hread, hnone, Option.isSome_some, ite_true]

theorem frontierBoot_seekRun
    (tm : MultiTapeTM k Bool State) (input : List Bool) (origin L i : ℕ)
    (hfit : origin + input.length + 1 < L) (hi : i ≤ input.length) :
    MultiIsNthSuccessor (frontierWindowMachine tm) i
      (frontierBootWindow k input origin L 1 true false (.inl .seekEnd))
      (frontierBootWindow k input origin L (i + 1) true false (.inl .seekEnd)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    exact ⟨_, ih (by omega), frontierBoot_seekStep tm input origin L i hfit (by omega)⟩

theorem frontierBoot_markRight
    (tm : MultiTapeTM k Bool State) (input : List Bool) (origin L : ℕ)
    (hfit : origin + input.length + 1 < L) :
    MultiIsSuccessor (frontierWindowMachine tm)
      (frontierBootWindow k input origin L (input.length + 1) true false (.inl .seekEnd))
      (frontierBootWindow k input origin L input.length true true (.inl .rewind)) := by
  have hread : frontierInputAt input (↑(input.length + 1) : ℤ) = none := by
    simp [frontierInputAt]
  refine frontierBoot_successor tm input origin L (input.length + 1) input.length
    (by omega) (by omega) true false true true _ _ .left (some true)
    (by simp [TMDir.toInt]) ?_ ?_
  · intro cell
    have hright : ((input.length : ℤ) + 1) ≠ 0 := by omega
    by_cases he : cell = (input.length : ℤ) + 1 <;>
      simp [frontierBootMarker, he, hright]
  · simp only [frontierWindowMachine, frontierTracks_input, hread, Option.isSome_none,
      Bool.false_eq_true, ite_false]

theorem frontierBoot_rewindStep
    (tm : MultiTapeTM k Bool State) (input : List Bool) (origin L i : ℕ)
    (hfit : origin + input.length + 1 < L) (hi : i < input.length) :
    MultiIsSuccessor (frontierWindowMachine tm)
      (frontierBootWindow k input origin L (i + 1) true true (.inl .rewind))
      (frontierBootWindow k input origin L i true true (.inl .rewind)) := by
  have hmarker :
      frontierBootMarker input.length true true (↑(i + 1) : ℤ) ≠ some false := by
    simp [frontierBootMarker]
    omega
  refine frontierBoot_successor tm input origin L (i + 1) i (by omega) (by omega)
    true true true true _ _ .left (frontierBootMarker input.length true true (↑(i + 1) : ℤ))
    (by simp [TMDir.toInt]) ?_ ?_
  · intro cell
    split
    · next he => rw [he]
    · rfl
  · simp only [frontierWindowMachine, frontierTracks_marker, hmarker, ite_false]

theorem frontierBoot_rewindRun
    (tm : MultiTapeTM k Bool State) (input : List Bool) (origin L i : ℕ)
    (hfit : origin + input.length + 1 < L) (hi : i ≤ input.length) :
    MultiIsNthSuccessor (frontierWindowMachine tm) i
      (frontierBootWindow k input origin L i true true (.inl .rewind))
      (frontierBootWindow k input origin L 0 true true (.inl .rewind)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hs := frontierBoot_rewindStep tm input origin L i hfit (by omega)
    have hfirst : MultiIsNthSuccessor (frontierWindowMachine tm) 1
        (frontierBootWindow k input origin L (i + 1) true true (.inl .rewind))
        (frontierBootWindow k input origin L i true true (.inl .rewind)) := ⟨_, rfl, hs⟩
    have hr := (multiIsNthSuccessor_add (frontierWindowMachine tm) 1 i _ _).mpr
      ⟨_, hfirst, ih (by omega)⟩
    simpa only [Nat.add_comm 1 i] using hr

theorem frontierBoot_enter
    (tm : MultiTapeTM k Bool State) (input : List Bool) (origin L : ℕ)
    (hfit : origin + input.length + 1 < L) :
    MultiIsSuccessor (frontierWindowMachine tm)
      (frontierBootWindow k input origin L 0 true true (.inl .rewind))
      (frontierBootWindow k input origin L 1 true true (.inr (some tm.q₀, .empty))) := by
  refine frontierBoot_successor tm input origin L 0 1 (by omega) (by omega)
    true true true true _ _ .right (some false) (by rfl) ?_ ?_
  · intro cell
    by_cases he : cell = 0 <;> simp [frontierBootMarker, he]
  · simp [frontierWindowMachine, frontierBootMarker]

end Boot

section Initial

variable {k K : ℕ} {State : Type}

theorem frontierBootWindow_initial (w : Fin K → Bool) (u : ℕ) :
    frontierBootWindow k (List.ofFn w) (2 * 2 ^ u) (8 * 2 ^ u) 0 false false
      (.inl .markLeft : FrontierWindowState State) =
      multiInitialConfig (k + 2) K w (.inl .markLeft : FrontierWindowState State) u := by
  funext cell track
  let origin : ℕ := 2 * 2 ^ u
  have hs : 0 < (cell : ℤ) - (origin : ℤ) ↔ origin < cell.val := by omega
  have hindex : ((cell : ℤ) - (origin : ℤ)).toNat =
      cell.val - origin := by omega
  have hstate : ((cell : ℤ) = (origin : ℤ)) ↔ cell.val = origin := by omega
  change (frontierBootWindow k (List.ofFn w) origin (8 * 2 ^ u) 0 false false
    (.inl .markLeft : FrontierWindowState State) cell track = _)
  refine Prod.ext ?_ ?_
  · refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun i => ?_) j) track
    · change (frontierInputAt (List.ofFn w) ((cell : ℤ) - origin) =
        if origin < cell.val then inputSymbol K w (cell.val - origin - 1) else none)
      simp only [frontierInputAt, hs, hindex, inputSymbol, List.getElem?_ofFn]
    · simp [frontierBootWindow, frontierBootSymbols, frontierBootMarker, multiInitialConfig]
    · simp [frontierBootWindow, frontierBootSymbols, multiInitialConfig]
  · have hheads : frontierBootHeads k origin 0 track = (origin : ℤ) := by
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun i => ?_) j) track <;>
        simp [frontierBootHeads]
    simp only [frontierBootWindow, hheads, multiInitialConfig, hstate, origin]

theorem frontierBootWindow_enter_eq
    (tm : MultiTapeTM k Bool State) (input : List Bool) (origin L : ℕ) :
    frontierBootWindow k input origin L 1 true true (.inr (some tm.q₀, .empty)) =
      frontierWindow (tm.initCfg input) origin L := by
  funext cell track
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun i => ?_) j) track <;>
    simp [frontierBootWindow, frontierBootHeads, frontierBootSymbols, frontierBootMarker,
      frontierWindow, frontierHeads, frontierContents, frontierInputMarker, frontierRunningState,
      MultiTapeNTM.initCfg, Cfg.init, FrontierVerdict.ofWord]

/-- The window machine initializes the native input and work heads in exactly `2n + 3` steps. -/
theorem frontierBoot_run
    (tm : MultiTapeTM k Bool State) (input : List Bool) (origin L : ℕ)
    (hfit : origin + input.length + 1 < L) :
    MultiIsNthSuccessor (frontierWindowMachine tm) (2 * input.length + 3)
      (frontierBootWindow k input origin L 0 false false (.inl .markLeft))
      (frontierWindow (tm.initCfg input) origin L) := by
  let M := frontierWindowMachine tm
  have hleft : MultiIsNthSuccessor M 1
      (frontierBootWindow k input origin L 0 false false (.inl .markLeft))
      (frontierBootWindow k input origin L 1 true false (.inl .seekEnd)) :=
    ⟨_, rfl, frontierBoot_markLeft tm input origin L hfit⟩
  have hseek := frontierBoot_seekRun tm input origin L input.length hfit le_rfl
  have hright : MultiIsNthSuccessor M 1
      (frontierBootWindow k input origin L (input.length + 1) true false (.inl .seekEnd))
      (frontierBootWindow k input origin L input.length true true (.inl .rewind)) :=
    ⟨_, rfl, frontierBoot_markRight tm input origin L hfit⟩
  have hrewind := frontierBoot_rewindRun tm input origin L input.length hfit le_rfl
  have henter : MultiIsNthSuccessor M 1
      (frontierBootWindow k input origin L 0 true true (.inl .rewind))
      (frontierWindow (tm.initCfg input) origin L) := by
    rw [← frontierBootWindow_enter_eq]
    exact ⟨_, rfl, frontierBoot_enter tm input origin L hfit⟩
  have hp₁ := (multiIsNthSuccessor_add M 1 input.length _ _).mpr ⟨_, hleft, hseek⟩
  have hp₂ := (multiIsNthSuccessor_add M (1 + input.length) 1 _ _).mpr ⟨_, hp₁, hright⟩
  have hp₃ := (multiIsNthSuccessor_add M (1 + input.length + 1) input.length _ _).mpr
    ⟨_, hp₂, hrewind⟩
  have hp₄ := (multiIsNthSuccessor_add M (1 + input.length + 1 + input.length) 1 _ _).mpr
    ⟨_, hp₃, henter⟩
  simpa only [show 1 + input.length + 1 + input.length + 1 = 2 * input.length + 3 by omega]
    using hp₄

end Initial

section Acceptance

variable {k : ℕ} {State : Type}

theorem frontierStep_unique (tm : MultiTapeTM k Bool State) {L : ℕ}
    {σ σ₁ σ₂ : MultiTMConfig TapeAlphabet (FrontierWindowState State) (k + 2) L}
    (hv : MultiValid σ) (h₁ : MultiIsSuccessor (frontierWindowMachine tm) σ σ₁)
    (h₂ : MultiIsSuccessor (frontierWindowMachine tm) σ σ₂) : σ₁ = σ₂ := by
  obtain ⟨q₁, heads₁, hhead₁, -, s₁, nh₁, hstate₁, hmove₁, heq₁⟩ := h₁
  obtain ⟨q₂, heads₂, hhead₂, -, s₂, nh₂, hstate₂, hmove₂, heq₂⟩ := h₂
  have hheads : heads₁ = heads₂ :=
    (MultiValid.eq_heads_of_witness hv hhead₁).trans
      (MultiValid.eq_heads_of_witness hv hhead₂).symm
  subst heads₂
  have hq : q₁ = q₂ := Option.some.inj ((hhead₁ 0).symm.trans (hhead₂ 0))
  subst q₂
  have hs : s₁ = s₂ := hstate₁.trans hstate₂.symm
  subst s₂
  funext i j
  have hnh : (nh₁ j : ℤ) = (nh₂ j : ℤ) := (hmove₁ j).trans (hmove₂ j).symm
  rw [heq₁ i j, heq₂ i j, hnh, hs]

theorem frontierRun_unique (tm : MultiTapeTM k Bool State) {L : ℕ} (n : ℕ)
    {σ σ₁ σ₂ : MultiTMConfig TapeAlphabet (FrontierWindowState State) (k + 2) L}
    (hv : MultiValid σ) (h₁ : MultiIsNthSuccessor (frontierWindowMachine tm) n σ σ₁)
    (h₂ : MultiIsNthSuccessor (frontierWindowMachine tm) n σ σ₂) : σ₁ = σ₂ := by
  induction n generalizing σ₁ σ₂ with
  | zero => exact h₁.trans h₂.symm
  | succ n ih =>
    obtain ⟨mid₁, hmid₁, hs₁⟩ := h₁
    obtain ⟨mid₂, hmid₂, hs₂⟩ := h₂
    have hm := ih hmid₁ hmid₂
    subst mid₂
    obtain ⟨hvm, -, -⟩ := multiIsNthSuccessor_locality (frontierWindowMachine tm) hmid₁ hv
    exact frontierStep_unique tm hvm hs₁ hs₂

theorem frontierWindow_head_state {input : List Bool} (cfg : Cfg k Bool State input)
    {origin : ℤ} {L : ℕ} (hfit : frontierHeadsIn cfg origin L)
    (hv : MultiValid (frontierWindow cfg origin L)) (j : Fin (k + 2)) :
    (frontierWindow cfg origin L (MultiValid.heads hv j) j).2 =
      some (frontierRunningState cfg) := by
  have hh (j : Fin (k + 2)) :
      (frontierWindow cfg origin L (frontierHeadIndex hfit j) j).2 =
        some (frontierRunningState cfg) := by
    simp [frontierWindow, frontierHeadIndex, Int.toNat_of_nonneg (hfit j).1]
  rw [← MultiValid.eq_heads_of_witness hv hh]
  exact hh j

/-- A native Frontier decider gives the local two-block bounded-halting predicate, using exactly
`2*K + 3` setup steps and one window step per native step thereafter. -/
theorem frontierBH_accepts_iff (tm : MultiTapeTM k Bool State) {K : ℕ}
    (w : Fin K → Bool) (u B : ℕ) (hK : K < 2 ^ u) (hB : 2 * K + 3 + B ≤ 2 * 2 ^ u)
    (hhalt : (tm.runFrom (tm.initCfg (List.ofFn w)) B).state = none) :
    (frontierBHMachine tm).Accepts K w u ↔
      (tm.runFrom (tm.initCfg (List.ofFn w)) B).output = [true] := by
  let width := 2 ^ u
  let input := List.ofFn w
  let M := frontierWindowMachine tm
  let σI := multiInitialConfig (k + 2) K w (frontierBHMachine tm).qStart u
  let cfg := tm.runFrom (tm.initCfg input) B
  let σF := frontierWindow cfg (2 * (width : ℤ)) (8 * width)
  let extra := 2 * width - (2 * K + 3)
  have hw : 0 < width := Nat.two_pow_pos u
  have hlen : input.length = K := List.length_ofFn
  have hB' : 2 * K + 3 + B ≤ 2 * width := hB
  have hK' : K < width := hK
  have hboot : MultiIsNthSuccessor M (2 * K + 3) σI
      (frontierWindow (tm.initCfg input) (2 * (width : ℤ)) (8 * width)) := by
    have hb := frontierBoot_run tm input (2 * width) (8 * width) (by omega)
    rw [hlen, frontierBootWindow_initial] at hb
    simpa only [width, σI, M, frontierBHMachine, Nat.cast_mul, Nat.cast_ofNat] using hb
  have hrun : MultiIsNthSuccessor M extra
      (frontierWindow (tm.initCfg input) (2 * (width : ℤ)) (8 * width)) σF := by
    have hr := frontierWindow_run_from_init (input := input) tm width extra hw (by omega)
      (by omega)
    rwa [tm.runFrom_eq_of_halt _ (by omega : B ≤ extra) hhalt] at hr
  have htrace : MultiIsNthSuccessor M (width + width) σI σF := by
    have hc := (multiIsNthSuccessor_add M (2 * K + 3) extra _ _).mpr ⟨_, hboot, hrun⟩
    rwa [show 2 * K + 3 + extra = width + width by dsimp [extra]; omega] at hc
  have hsafe : MultiSafe σI := multiSafe_initialConfig _ _ _ _ _
  obtain ⟨hv, -, -⟩ := multiIsNthSuccessor_locality M htrace hsafe.choose
  have hfit : frontierHeadsIn cfg (2 * (width : ℤ)) (8 * width) :=
    frontierHeadsIn_run (input := input) tm width B hw (by omega) (by omega)
  have hstate : frontierRunningState cfg = (frontierBHMachine tm).qAccept ↔
      cfg.output = [true] := by
    change (Sum.inr (cfg.state, FrontierVerdict.ofWord cfg.output) =
      Sum.inr (none, FrontierVerdict.accept)) ↔ _
    have hh : cfg.state = none := hhalt
    rw [hh]
    generalize cfg.output = output
    rcases output with _ | ⟨b, _ | ⟨c, bs⟩⟩
    · simp [FrontierVerdict.ofWord]
    · cases b <;> simp [FrontierVerdict.ofWord]
    · simp [FrontierVerdict.ofWord]
  constructor
  · rintro ⟨mid, final, hgood, hv', haccept⟩
    have ht := (multiIsNthSuccessor_add M width width σI final).mpr
      ⟨mid, hgood.2.1, hgood.2.2⟩
    have he := frontierRun_unique tm (width + width) hsafe.choose ht htrace
    subst final
    exact hstate.mp (Option.some.inj ((frontierWindow_head_state cfg hfit hv' 0).symm.trans
      (haccept 0)))
  · intro hout
    obtain ⟨mid, hmid, hfinal⟩ := (multiIsNthSuccessor_add M width width σI σF).mp htrace
    refine ⟨mid, σF, ⟨hsafe, hmid, hfinal⟩, hv, ?_⟩
    intro j
    rw [frontierWindow_head_state cfg hfit hv j, hstate.mpr hout]

end Acceptance

end PCP.BGHSV05
