import PCP.BGHSV05.Machine.LayeredEval.FrontierFrameCursor
import PCP.BGHSV05.Machine.LayeredEval.FrontierParse

/-! A native tokenizer from evaluator wire frames to Frontier's framed field stream. -/

namespace PCP.BGHSV05

open Turing Turing.MultiTapeTM

inductive ProgramMarkerProbe where
  | empty | first | seen | other
  deriving DecidableEq

def ProgramMarkerProbe.advance : ProgramMarkerProbe → Bool → ProgramMarkerProbe
  | .empty, true => .first
  | .first, false => .seen
  | _, _ => .other

theorem programMarkerProbe_other (bits : List Bool) :
    bits.foldl ProgramMarkerProbe.advance .other = .other := by
  induction bits with
  | nil => rfl
  | cons b bs ih => cases b <;> exact ih

theorem programMarkerProbe_iff (bits : List Bool) :
    bits.foldl ProgramMarkerProbe.advance .empty = .seen ↔ bits = [true, false] := by
  cases bits with
  | nil => decide
  | cons b bits =>
    cases b with
    | false =>
      change bits.foldl ProgramMarkerProbe.advance .other = .seen ↔ _
      rw [programMarkerProbe_other]
      simp
    | true =>
      cases bits with
      | nil => decide
      | cons b bits =>
        cases b with
        | false =>
          cases bits with
          | nil => decide
          | cons b bits =>
            change bits.foldl ProgramMarkerProbe.advance .other = .seen ↔ _
            rw [programMarkerProbe_other]
            simp
        | true =>
          change bits.foldl ProgramMarkerProbe.advance .other = .seen ↔ _
          rw [programMarkerProbe_other]
          simp

inductive FrameTokenizerPhase where
  | init | count | read (probe : ProgramMarkerProbe)
  | emitBit (probe : ProgramMarkerProbe) (bit : Bool) | report
  deriving DecidableEq

/-- Read and reframe one token at a time, stopping immediately after the program marker.
The final bit is a success status. If input ends during a token or before the program marker,
the status is false. -/
def frameTokenizerTable : MultiTapeMachine 1 Bool FrameTokenizerPhase Empty Id :=
  MultiTapeMachine.ofTr .init fun state input work =>
    match state with
    | .init => ⟨0, fun _ => (some (some false), 1), none, some .count⟩
    | .count =>
      match input with
      | some true => ⟨1, fun _ => (some (some true), 1), none, some .count⟩
      | some false => ⟨1, fun _ => (none, -1), none, some (.read .empty)⟩
      | none => ⟨0, fun _ => (none, 0), some false, none⟩
    | .read probe =>
      if work 0 = some false then
        ⟨0, fun _ => (some none, 0), some false,
          some (if probe = .seen then .report else .init)⟩
      else
        match input with
        | some b => ⟨1, fun _ => (some none, -1), some true, some (.emitBit (probe.advance b) b)⟩
        | none => ⟨0, fun _ => (none, 0), some false, none⟩
    | .emitBit probe b => ⟨0, fun _ => (none, 0), some b, some (.read probe)⟩
    | .report => ⟨0, fun _ => (none, 0), some true, none⟩

noncomputable def frameTokenizerTM : MultiTapeTM 1 Bool FrameTokenizerPhase :=
  frameTokenizerTable.toTM

def frameTokenizerCfg {input : List Bool} (q : Option FrameTokenizerPhase) (j : ℕ)
    (hj : j ≤ input.length) (marks : List Bool) (head : ℤ) (out : List Bool) :
    Cfg 1 Bool FrameTokenizerPhase input :=
  ⟨q, ⟨1 + j, by omega⟩, fun _ => tapeOfList marks, fun _ => head, out⟩

theorem frameTokenizer_step_init {input : List Bool} (j : ℕ) (hj : j ≤ input.length)
    (out : List Bool) :
    frameTokenizerTM.step (frameTokenizerCfg (.some .init) j hj [] 0 out) =
      frameTokenizerCfg (.some .count) j hj [false] 1 out := by
  rw [step_of_state rfl]
  have hwrite : Function.update (tapeOfList ([] : List Bool)) 0 (some false) =
      tapeOfList [false] := (tapeOfList_append_single [] false).symm
  tm_step [frameTokenizerTM, frameTokenizerTable, MultiTapeMachine.toTM, MultiTapeMachine.ofTr,
    MultiTapeMachine.Action.emptyOracleEquiv_step, frameTokenizerCfg, hwrite]

theorem frameTokenizer_step_count {input : List Bool} (j : ℕ) (hj : j < input.length)
    (hb : input[j] = true) (m : ℕ) (out : List Bool) :
    frameTokenizerTM.step (frameTokenizerCfg (.some .count) j hj.le
      (false :: List.replicate m true) (m + 1 : ℤ) out) =
      frameTokenizerCfg (.some .count) (j + 1) hj
        (false :: List.replicate (m + 1) true) (m + 2 : ℤ) out := by
  rw [step_of_state rfl, inputSymbolInner j rfl hj, hb]
  have hwrite := tapeOfList_append_single (false :: List.replicate m true) true
  have hrep : List.replicate m true ++ [true] = List.replicate (m + 1) true :=
    (List.replicate_add m 1 true).symm
  simp only [List.cons_append, hrep, List.length_cons, List.length_replicate, Nat.cast_add,
    Nat.cast_one] at hwrite
  tm_step [frameTokenizerTM, frameTokenizerTable, MultiTapeMachine.toTM, MultiTapeMachine.ofTr,
    MultiTapeMachine.Action.emptyOracleEquiv_step, frameTokenizerCfg, frameCursor_moveInput j hj,
    ← hwrite]

theorem frameTokenizer_step_delimiter {input : List Bool} (j : ℕ) (hj : j < input.length)
    (hb : input[j] = false) (m : ℕ) (out : List Bool) :
    frameTokenizerTM.step (frameTokenizerCfg (.some .count) j hj.le
      (false :: List.replicate m true) (m + 1 : ℤ) out) =
      frameTokenizerCfg (.some (.read .empty)) (j + 1) hj
        (false :: List.replicate m true) (m : ℤ) out := by
  rw [step_of_state rfl, inputSymbolInner j rfl hj, hb]
  have hhead : (m : ℤ) + 1 + (-1) = (m : ℤ) := by omega
  tm_step [frameTokenizerTM, frameTokenizerTable, MultiTapeMachine.toTM, MultiTapeMachine.ofTr,
    MultiTapeMachine.Action.emptyOracleEquiv_step, frameTokenizerCfg, frameCursor_moveInput j hj,
    hhead]

theorem frameTokenizer_step_read {input : List Bool} (j : ℕ) (hj : j < input.length)
    (m : ℕ) (probe : ProgramMarkerProbe) (out : List Bool) :
    frameTokenizerTM.step (frameTokenizerCfg (.some (.read probe)) j hj.le
      (false :: List.replicate (m + 1) true) (m + 1 : ℤ) out) =
      frameTokenizerCfg (.some (.emitBit (probe.advance input[j]) input[j])) (j + 1) hj
        (false :: List.replicate m true) (m : ℤ) (out ++ [true]) := by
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
  tm_step [frameTokenizerTM, frameTokenizerTable, MultiTapeMachine.toTM, MultiTapeMachine.ofTr,
    MultiTapeMachine.Action.emptyOracleEquiv_step, frameTokenizerCfg, frameCursor_moveInput j hj,
    hread, herase, hhead]

theorem frameTokenizer_step_emitBit {input : List Bool} (j : ℕ) (hj : j ≤ input.length)
    (marks : List Bool) (head : ℤ) (probe : ProgramMarkerProbe) (b : Bool) (out : List Bool) :
    frameTokenizerTM.step (frameTokenizerCfg (.some (.emitBit probe b)) j hj marks head out) =
      frameTokenizerCfg (.some (.read probe)) j hj marks head (out ++ [b]) := by
  rw [step_of_state rfl]
  tm_step [frameTokenizerTM, frameTokenizerTable, MultiTapeMachine.toTM, MultiTapeMachine.ofTr,
    MultiTapeMachine.Action.emptyOracleEquiv_step, frameTokenizerCfg]

theorem frameTokenizer_step_close {input : List Bool} (j : ℕ) (hj : j ≤ input.length)
    (probe : ProgramMarkerProbe) (out : List Bool) :
    frameTokenizerTM.step (frameTokenizerCfg (.some (.read probe)) j hj [false] 0 out) =
      frameTokenizerCfg (some (if probe = .seen then .report else .init)) j hj [] 0
        (out ++ [false]) := by
  rw [step_of_state rfl]
  have he : Function.update (tapeOfList [false]) 0 none = tapeOfList [] :=
    frameCursor_erase_last [] false
  tm_step [frameTokenizerTM, frameTokenizerTable, MultiTapeMachine.toTM, MultiTapeMachine.ofTr,
    MultiTapeMachine.Action.emptyOracleEquiv_step, frameTokenizerCfg, tapeOfList_zero, he]

theorem frameTokenizer_step_report {input : List Bool} (j : ℕ) (hj : j ≤ input.length)
    (out : List Bool) :
    frameTokenizerTM.step (frameTokenizerCfg (.some .report) j hj [] 0 out) =
      frameTokenizerCfg none j hj [] 0 (out ++ [true]) := by
  rw [step_of_state rfl]
  tm_step [frameTokenizerTM, frameTokenizerTable, MultiTapeMachine.toTM, MultiTapeMachine.ofTr,
    MultiTapeMachine.Action.emptyOracleEquiv_step, frameTokenizerCfg]



theorem frameTokenizer_run_count {input : List Bool} (n : ℕ) (rest : List Bool)
    (j m : ℕ) (hj : j ≤ input.length) (out : List Bool)
    (h : input.drop j = List.replicate n true ++ rest) :
    ∃ hj' : j + n ≤ input.length,
      frameTokenizerTM.runFrom (frameTokenizerCfg (.some .count) j hj
        (false :: List.replicate m true) (m + 1 : ℤ) out) n =
      frameTokenizerCfg (.some .count) (j + n) hj'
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
    have hstep : frameTokenizerTM.runFrom (frameTokenizerCfg (.some .count) j hj
        (false :: List.replicate m true) (m + 1 : ℤ) out) (n + 1) =
      frameTokenizerTM.runFrom ((frameTokenizerTM.step (frameTokenizerCfg (.some .count) j hj
        (false :: List.replicate m true) (m + 1 : ℤ) out))) n := by
      simpa only [Nat.add_comm 1 n, runFrom_one] using
        (runFrom_add (tm := frameTokenizerTM) (frameTokenizerCfg (.some .count) j hj
          (false :: List.replicate m true) (m + 1 : ℤ) out) 1 n)
    rw [hstep,
      frameTokenizer_step_count j hj₁ hb.symm m out]
    have he : (m : ℤ) + 2 = (↑(m + 1) : ℤ) + 1 := by push_cast; omega
    rw [he, hr]
    have hj' : j + 1 + n = j + (1 + n) := by omega
    have hm' : m + 1 + n = m + (1 + n) := by omega
    simp only [frameTokenizerCfg, hj', hm', Nat.add_comm 1 n]

theorem frameTokenizer_run_read {input : List Bool} (payload suffix : List Bool)
    (j : ℕ) (hj : j ≤ input.length) (probe : ProgramMarkerProbe) (out : List Bool)
    (h : input.drop j = payload ++ suffix) :
    ∃ hj' : j + payload.length ≤ input.length,
      frameTokenizerTM.runFrom (frameTokenizerCfg (.some (.read probe)) j hj
        (false :: List.replicate payload.length true) (payload.length : ℤ) out)
        (2 * payload.length) =
      frameTokenizerCfg (.some (.read (payload.foldl ProgramMarkerProbe.advance probe)))
        (j + payload.length) hj' [false] 0 (out ++ payload.flatMap (fun b => [true, b])) := by
  induction payload generalizing j probe out with
  | nil => exact ⟨hj, by simp only [List.length_nil, List.flatMap_nil, List.append_nil]; rfl⟩
  | cons b bs ih =>
    have hj₁ : j < input.length := by
      have hl := congrArg List.length h
      simp at hl
      omega
    have hd := List.drop_eq_getElem_cons hj₁
    rw [h, List.cons_append] at hd
    obtain ⟨hb, hrest⟩ := List.cons_eq_cons.mp hd
    obtain ⟨hj₂, hr⟩ := ih (j + 1) hj₁ (probe.advance input[j]) (out ++ [true] ++ [input[j]])
      hrest.symm
    refine ⟨by simp; omega, ?_⟩
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    have hstep : frameTokenizerTM.runFrom (frameTokenizerCfg (.some (.read probe)) j hj
        (false :: List.replicate (bs.length + 1) true) ((bs.length : ℤ) + 1) out)
        (2 * (bs.length + 1)) =
      frameTokenizerTM.runFrom (frameTokenizerTM.runFrom (frameTokenizerCfg (.some (.read probe))
        j hj (false :: List.replicate (bs.length + 1) true) ((bs.length : ℤ) + 1) out) 2)
        (2 * bs.length) := by
      have he : 2 + 2 * bs.length = 2 * (bs.length + 1) := by omega
      simpa only [he] using (runFrom_add (tm := frameTokenizerTM)
        (frameTokenizerCfg (.some (.read probe)) j hj
          (false :: List.replicate (bs.length + 1) true) ((bs.length : ℤ) + 1) out) 2
          (2 * bs.length))
    rw [hstep, show (2 : ℕ) = 1 + 1 by decide, runFrom_succ, runFrom_one,
      frameTokenizer_step_read j hj₁, frameTokenizer_step_emitBit, hr]
    have hj' : j + 1 + bs.length = j + (bs.length + 1) := by omega
    simp only [frameTokenizerCfg, hj', ← hb, List.foldl_cons, List.flatMap_cons, List.append_assoc,
      List.cons_append, List.nil_append]

/-- Re-encoding a complete token takes three steps per payload bit and three control steps. -/
theorem frameTokenizer_run_frame {input : List Bool} (payload suffix : List Bool)
    (j : ℕ) (hj : j ≤ input.length) (out : List Bool)
    (h : input.drop j = bghsv2Frame payload ++ suffix) :
    ∃ hj' : j + 2 * payload.length + 1 ≤ input.length,
      frameTokenizerTM.runFrom (frameTokenizerCfg (.some .init) j hj [] 0 out)
          (3 * payload.length + 3) =
        frameTokenizerCfg (some (if payload = [true, false] then .report else .init))
          (j + 2 * payload.length + 1) hj' [] 0 (out ++ frame payload) := by
  let n := payload.length
  have hheader : input.drop j = List.replicate n true ++ false :: (payload ++ suffix) := by
    simpa [n, bghsv2Frame, bghsv2UnaryNat, List.append_assoc] using h
  obtain ⟨hcnt, hrun⟩ :=
    frameTokenizer_run_count n (false :: (payload ++ suffix)) j 0 hj out hheader
  have hd : input.drop (j + n) = false :: (payload ++ suffix) := by
    rw [← List.drop_drop, hheader]
    simpa only [List.length_replicate] using
      (List.drop_left (l₁ := List.replicate n true) (l₂ := false :: (payload ++ suffix)))
  have hj₁ : j + n < input.length := by
    have hl := congrArg List.length hd
    simp at hl
    omega
  obtain ⟨hb, hp⟩ := List.cons_eq_cons.mp ((List.drop_eq_getElem_cons hj₁).symm.trans hd)
  obtain ⟨hread, hr⟩ := frameTokenizer_run_read payload suffix (j + n + 1) hj₁ .empty out hp
  have hpos : j + n + 1 + payload.length = j + 2 * payload.length + 1 := by dsimp [n]; omega
  refine ⟨hpos ▸ hread, ?_⟩
  rw [show 3 * payload.length + 3 = (1 + n) + 1 + 2 * payload.length + 1 by dsimp [n]; omega,
    runFrom_succ, runFrom_add _ ((1 + n) + 1), runFrom_succ, runFrom_add _ 1,
    runFrom_one, frameTokenizer_step_init]
  simp only [List.replicate_zero, Nat.cast_zero, zero_add] at hrun
  rw [hrun, frameTokenizer_step_delimiter (j + n) hj₁ hb, hr, frameTokenizer_step_close]
  simp only [frameTokenizerCfg, hpos, programMarkerProbe_iff, frame, List.append_assoc]

def frameTokenizerWire (payloads : List (List Bool)) : List Bool :=
  (payloads.map bghsv2Frame).flatten

def frameTokenizerCost (payloads : List (List Bool)) : ℕ :=
  (payloads.map fun p => 3 * p.length + 3).sum

theorem frameTokenizerWire_cons (p : List Bool) (ps : List (List Bool)) :
    frameTokenizerWire (p :: ps) = bghsv2Frame p ++ frameTokenizerWire ps := rfl

theorem frameTokenizerWire_frame_length (bits : List Bool) :
    (bghsv2Frame bits).length = 2 * bits.length + 1 := by
  simp [bghsv2Frame, bghsv2UnaryNat]
  omega

theorem frameTokenizerCost_le (ps : List (List Bool)) :
    frameTokenizerCost ps ≤ 3 * (frameTokenizerWire ps).length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [frameTokenizerCost, List.map_cons, List.sum_cons, frameTokenizerWire_cons,
      List.length_append, frameTokenizerWire_frame_length] at *
    omega

theorem frameTokenizer_run_frames {input : List Bool} (ps : List (List Bool)) (suffix : List Bool)
    (j : ℕ) (hj : j ≤ input.length) (out : List Bool)
    (h : input.drop j = frameTokenizerWire ps ++ suffix)
    (hmarker : ∀ p ∈ ps, p ≠ [true, false]) :
    ∃ hk : j + (frameTokenizerWire ps).length ≤ input.length,
      frameTokenizerTM.runFrom (frameTokenizerCfg (.some .init) j hj [] 0 out)
          (frameTokenizerCost ps) =
        frameTokenizerCfg (.some .init) (j + (frameTokenizerWire ps).length) hk [] 0
          (out ++ encList encBits ps) := by
  induction ps generalizing j out with
  | nil => exact ⟨hj, by simp only [encList_nil, List.append_nil]; rfl⟩
  | cons p ps ih =>
    have hr : input.drop j = bghsv2Frame p ++ (frameTokenizerWire ps ++ suffix) := by
      rwa [frameTokenizerWire_cons, List.append_assoc] at h
    obtain ⟨hk, hfirst⟩ := frameTokenizer_run_frame p (frameTokenizerWire ps ++ suffix) j hj out hr
    have hmin : p ≠ [true, false] := hmarker p (by simp)
    rw [ite_eq_right hmin] at hfirst
    have hpos : j + 2 * p.length + 1 = j + (bghsv2Frame p).length := by
      rw [frameTokenizerWire_frame_length]; omega
    have htail : input.drop (j + 2 * p.length + 1) = frameTokenizerWire ps ++ suffix := by
      rw [hpos, ← List.drop_drop, hr]
      exact List.drop_left
    obtain ⟨hEnd, hrest⟩ := ih _ hk (out ++ frame p) htail
      (fun q hq => hmarker q (by simp [hq]))
    refine ⟨by
      rw [frameTokenizerWire_cons, List.length_append, frameTokenizerWire_frame_length]
      omega, ?_⟩
    simp only [frameTokenizerCost, List.map_cons, List.sum_cons]
    rw [runFrom_add _ (3 * p.length + 3), hfirst]
    change frameTokenizerTM.runFrom _ (frameTokenizerCost ps) = _
    rw [hrest]
    simp only [frameTokenizerCfg, frameTokenizerWire_cons, List.length_append,
      frameTokenizerWire_frame_length, encList_cons, encBits_apply, List.append_assoc,
      Nat.add_assoc]

theorem frameTokenizerWire_append (xs ys : List (List Bool)) :
    frameTokenizerWire (xs ++ ys) = frameTokenizerWire xs ++ frameTokenizerWire ys := by
  simp [frameTokenizerWire]

/-- Tokenize every frame up to and including the program marker, without reading the suffix. -/
theorem frameTokenizer_run_programFrames {input : List Bool} (ps : List (List Bool))
    (suffix : List Bool) (j : ℕ) (hj : j ≤ input.length) (out : List Bool)
    (h : input.drop j = frameTokenizerWire (ps ++ [[true, false]]) ++ suffix)
    (hmarker : ∀ p ∈ ps, p ≠ [true, false]) :
    let endPos := j + (frameTokenizerWire (ps ++ [[true, false]])).length
    ∃ hEnd : endPos ≤ input.length,
      input.drop endPos = suffix ∧
      frameTokenizerTM.runFrom (frameTokenizerCfg (.some .init) j hj [] 0 out)
        (frameTokenizerCost ps + 10) =
      frameTokenizerCfg none endPos hEnd [] 0
        (out ++ encList encBits (ps ++ [[true, false]]) ++ [true]) := by
  have hwhole := h
  have hwire : frameTokenizerWire [[true, false]] = bghsv2Frame [true, false] := rfl
  rw [frameTokenizerWire_append, hwire, List.append_assoc] at h
  obtain ⟨hfirst, hrun⟩ := frameTokenizer_run_frames ps (bghsv2Frame [true, false] ++ suffix)
    j hj out h hmarker
  have htail : input.drop (j + (frameTokenizerWire ps).length) =
      bghsv2Frame [true, false] ++ suffix := by
    rw [← List.drop_drop, h]
    exact List.drop_left
  obtain ⟨hmarkEnd, hmark⟩ := frameTokenizer_run_frame [true, false] suffix
    (j + (frameTokenizerWire ps).length) hfirst (out ++ encList encBits ps) htail
  have hend : j + (frameTokenizerWire ps).length + 2 * ([true, false] : List Bool).length + 1 =
      j + (frameTokenizerWire (ps ++ [[true, false]])).length := by
    rw [frameTokenizerWire_append, hwire, List.length_append, frameTokenizerWire_frame_length]
    omega
  refine ⟨hend ▸ hmarkEnd, ?_, ?_⟩
  · rw [← List.drop_drop, hwhole]
    exact List.drop_left
  · rw [runFrom_add _ (frameTokenizerCost ps) 10, hrun, show (10 : ℕ) = 9 + 1 by rfl,
      runFrom_succ]
    change frameTokenizerTM.step (frameTokenizerTM.runFrom _ (3 * ([true, false] : List Bool).length + 3)) = _
    rw [hmark, ite_eq_left rfl, frameTokenizer_step_report]
    simp only [frameTokenizerCfg, hend, encList_append, encList_cons, encBits_apply, encList_nil,
      List.append_nil, List.append_assoc]

theorem parserLayerPayloads_noProgramMarker (layer : List LayerGate) :
    ∀ p ∈ parserLayerPayloads layer, p ≠ [true, false] := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨g, -, hg⟩ := List.mem_flatMap.mp hp
    obtain ⟨n, -, rfl⟩ := List.mem_map.mp hg
    intro he
    have hn := eccCanonicalBinary_encodeNat n
    rw [he] at hn
    contradiction
  · obtain rfl := List.mem_singleton.mp hp
    decide

/-- The raw tokenizer consumes the original program prefix and hands off exactly its suffix. -/
theorem frameTokenizer_run_program (program : LayeredProgram) (suffix out : List Bool) :
    let input := (program.map encodeLayer).flatten ++ progTerm ++ suffix
    let endPos := ((program.map encodeLayer).flatten ++ progTerm).length
    ∃ hEnd : endPos ≤ input.length,
      input.drop endPos = suffix ∧
      frameTokenizerTM.runFrom
        (frameTokenizerCfg (input := input) (.some .init) 0 (Nat.zero_le _) [] 0 out)
        (frameTokenizerCost (program.flatMap parserLayerPayloads) + 10) =
      frameTokenizerCfg none endPos hEnd [] 0
        (out ++ encList encBits (parserProgramPayloads program) ++ [true]) := by
  let ps := program.flatMap parserLayerPayloads
  let input := (program.map encodeLayer).flatten ++ progTerm ++ suffix
  have hwire : frameTokenizerWire (ps ++ [[true, false]]) =
      (program.map encodeLayer).flatten ++ progTerm := parserProgramPayloads_wire program
  have hread : input.drop 0 = frameTokenizerWire (ps ++ [[true, false]]) ++ suffix := by
    rw [List.drop_zero, hwire]
  have hn : ∀ p ∈ ps, p ≠ [true, false] := by
    intro p hp
    obtain ⟨layer, -, hl⟩ := List.mem_flatMap.mp hp
    exact parserLayerPayloads_noProgramMarker layer p hl
  have hc := frameTokenizer_run_programFrames ps suffix 0 (Nat.zero_le _) out hread hn
  simpa only [hwire, Nat.zero_add, parserProgramPayloads, ps, input] using hc

/-- The tokenizer can be sequenced directly with a suffix-consuming stage. Its bounds depend on
the prefix alone, including on inputs with a much longer unread suffix. -/
theorem transformsTapesAt_frameTokenizer (ps : List (List Bool))
    (hmarker : ∀ p ∈ ps, p ≠ [true, false]) :
    TransformsTapesAt frameTokenizerTM
      (fun input p ws => ∃ (j : ℕ) (suffix : List Bool),
        p.val = j + 1 ∧ ws = (fun _ => []) ∧
          input.drop j = frameTokenizerWire (ps ++ [[true, false]]) ++ suffix)
      (fun _ p _ p' ws' emitted =>
        p'.val = p.val + (frameTokenizerWire (ps ++ [[true, false]])).length ∧
        ws' = (fun _ => []) ∧ emitted = encList encBits (ps ++ [[true, false]]) ++ [true])
      (3 * (frameTokenizerWire ps).length + 10) (3 * (frameTokenizerWire ps).length + 11) := by
  intro input p ws out hp
  obtain ⟨j, rest, hj, rfl, hraw⟩ := hp
  have hj' : j ≤ input.length := by have := p.isLt; omega
  obtain ⟨hk, -, hr⟩ := frameTokenizer_run_programFrames ps rest j hj' out hraw hmarker
  let p' : Fin (input.length + 2) :=
    ⟨1 + (j + (frameTokenizerWire (ps ++ [[true, false]])).length), by omega⟩
  have hpos : p = (⟨1 + j, by omega⟩ : Fin (input.length + 2)) :=
    Fin.ext (show p.val = 1 + j by omega)
  have hq : frameTokenizerTM.q₀ = .init := rfl
  have htime := frameTokenizerCost_le ps
  have hrun : frameTokenizerTM.runFrom
      (wordsCfgAt input p (some frameTokenizerTM.q₀) (fun _ => []) out)
      (frameTokenizerCost ps + 10) =
      wordsCfgAt input p' none (fun _ => [])
        (out ++ (encList encBits (ps ++ [[true, false]]) ++ [true])) := by
    rw [hpos]
    simpa only [wordsCfgAt, frameTokenizerCfg, p', List.append_assoc, List.length_nil, Nat.cast_zero, hq]
      using hr
  have hhalt : (frameTokenizerTM.runFrom
      (wordsCfgAt input p (some frameTokenizerTM.q₀) (fun _ => []) out)
      (frameTokenizerCost ps + 10)).state = none := by rw [hrun]; rfl
  refine ⟨p', fun _ => [], _, ?_, ⟨by dsimp [p']; omega, rfl, rfl⟩, ?_⟩
  · rwa [frameTokenizerTM.runFrom_eq_of_halt _ (by omega) hhalt]
  · have hsp := (MultiTapeNTM.RunPath.ofDeterministic frameTokenizerTM
      (wordsCfgAt input p (some frameTokenizerTM.q₀) (fun _ => []) out)
      (3 * (frameTokenizerWire ps).length + 10)).space_le_mul_time_add_one
    change _ ≤ 1 * ((3 * (frameTokenizerWire ps).length + 10) + 1) at hsp
    simpa only [Nat.one_mul, Nat.add_assoc] using hsp

end PCP.BGHSV05
