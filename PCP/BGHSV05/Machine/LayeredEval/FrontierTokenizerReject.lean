import PCP.BGHSV05.Machine.LayeredEval.FrontierTokenizer

/-! Rejection of incomplete evaluator frame streams. -/

namespace PCP.BGHSV05

open Turing Turing.MultiTapeTM

theorem frameTokenizer_step_count_end (input : List Bool) (m : ℕ) (out : List Bool) :
    frameTokenizerTM.step (frameTokenizerCfg (input := input) (.some .count) input.length le_rfl
      (false :: List.replicate m true) (m + 1 : ℤ) out) =
      frameTokenizerCfg none input.length le_rfl (false :: List.replicate m true)
        (m + 1 : ℤ) (out ++ [false]) := by
  rw [step_of_state rfl, inputSymbol_eq_none_of_boundary (.inr (by simp [frameTokenizerCfg]; omega))]
  tm_step [frameTokenizerTM, frameTokenizerTable, MultiTapeMachine.toTM, MultiTapeMachine.ofTr,
    MultiTapeMachine.Action.emptyOracleEquiv_step, frameTokenizerCfg]

theorem frameTokenizer_step_read_end (input : List Bool) (m : ℕ)
    (probe : ProgramMarkerProbe) (out : List Bool) :
    frameTokenizerTM.step (frameTokenizerCfg (input := input) (.some (.read probe))
      input.length le_rfl (false :: List.replicate (m + 1) true) (m + 1 : ℤ) out) =
      frameTokenizerCfg none input.length le_rfl (false :: List.replicate (m + 1) true)
        (m + 1 : ℤ) (out ++ [false]) := by
  rw [step_of_state rfl, inputSymbol_eq_none_of_boundary (.inr (by simp [frameTokenizerCfg]; omega))]
  have hread : tapeOfList (false :: List.replicate (m + 1) true) ((m : ℤ) + 1) = some true := by
    rw [← Nat.cast_succ, tapeOfList_ofNat]
    simp
  tm_step [frameTokenizerTM, frameTokenizerTable, MultiTapeMachine.toTM, MultiTapeMachine.ofTr,
    MultiTapeMachine.Action.emptyOracleEquiv_step, frameTokenizerCfg, hread]

theorem frameTokenizer_run_read_remaining {input : List Bool} (payload suffix : List Bool)
    (remain : ℕ) (j : ℕ) (hj : j ≤ input.length) (probe : ProgramMarkerProbe) (out : List Bool)
    (h : input.drop j = payload ++ suffix) :
    ∃ hj' : j + payload.length ≤ input.length,
      frameTokenizerTM.runFrom (frameTokenizerCfg (.some (.read probe)) j hj
        (false :: List.replicate (payload.length + remain) true)
        (↑(payload.length + remain) : ℤ) out) (2 * payload.length) =
      frameTokenizerCfg (.some (.read (payload.foldl ProgramMarkerProbe.advance probe)))
        (j + payload.length) hj' (false :: List.replicate remain true) remain
        (out ++ payload.flatMap (fun b => [true, b])) := by
  induction payload generalizing j probe out with
  | nil =>
    exact ⟨hj, by simp only [List.length_nil, Nat.zero_add, List.flatMap_nil, List.append_nil]; rfl⟩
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
    simp only [List.length_cons]
    have hmarks : bs.length + 1 + remain = bs.length + remain + 1 := by omega
    rw [hmarks, Nat.cast_add, Nat.cast_one]
    have hstep : frameTokenizerTM.runFrom (frameTokenizerCfg (.some (.read probe)) j hj
        (false :: List.replicate (bs.length + remain + 1) true) (↑(bs.length + remain) + 1 : ℤ) out)
        (2 * (bs.length + 1)) =
      frameTokenizerTM.runFrom (frameTokenizerTM.runFrom (frameTokenizerCfg (.some (.read probe))
        j hj (false :: List.replicate (bs.length + remain + 1) true)
          (↑(bs.length + remain) + 1 : ℤ) out) 2) (2 * bs.length) := by
      have he : 2 + 2 * bs.length = 2 * (bs.length + 1) := by omega
      simpa only [he] using (runFrom_add (tm := frameTokenizerTM)
        (frameTokenizerCfg (.some (.read probe)) j hj
          (false :: List.replicate (bs.length + remain + 1) true)
          (↑(bs.length + remain) + 1 : ℤ) out) 2 (2 * bs.length))
    rw [hstep, show (2 : ℕ) = 1 + 1 by decide, runFrom_succ, runFrom_one,
      frameTokenizer_step_read j hj₁, frameTokenizer_step_emitBit, hr]
    have hj' : j + 1 + bs.length = j + (bs.length + 1) := by omega
    simp only [frameTokenizerCfg, hj', ← hb, List.foldl_cons, List.flatMap_cons, List.append_assoc,
      List.cons_append, List.nil_append]

theorem frameTokenizer_run_badFrame {input : List Bool} (j : ℕ) (hj : j ≤ input.length)
    (out : List Bool) (h : bghsv2DecodeFrame (input.drop j) = none) :
    ∃ (steps : ℕ) (marks : List Bool) (head : ℤ) (available : List Bool),
      steps ≤ 2 * (input.length - j) + 2 ∧
      frameTokenizerTM.runFrom (frameTokenizerCfg (.some .init) j hj [] 0 out) steps =
        frameTokenizerCfg none input.length le_rfl marks head
          (out ++ available.flatMap (fun b => [true, b]) ++ [false]) := by
  cases hd : bghsv2DecodeUnary (input.drop j) with
  | none =>
    let n := input.length - j
    have hw : input.drop j = List.replicate n true ++ [] := by
      simpa [n] using frameCursor_unary_none _ hd
    obtain ⟨hcnt, hc⟩ := frameTokenizer_run_count n [] j 0 hj out hw
    have hpos : j + n = input.length := by dsimp [n]; omega
    simp only [List.replicate_zero, Nat.cast_zero, zero_add] at hc
    have hcfg : frameTokenizerCfg (.some .count) (j + n) hcnt
        (false :: List.replicate n true) (↑n + 1 : ℤ) out =
      frameTokenizerCfg (input := input) (.some .count) input.length le_rfl
        (false :: List.replicate n true) (↑n + 1 : ℤ) out := by
      simp only [frameTokenizerCfg, hpos]
    refine ⟨1 + n + 1, false :: List.replicate n true, ↑n + 1, [], by dsimp [n]; omega, ?_⟩
    rw [runFrom_succ, runFrom_add, runFrom_one, frameTokenizer_step_init, hc, hcfg,
      frameTokenizer_step_count_end]
    simp only [List.flatMap_nil, List.append_nil]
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
    obtain ⟨hcnt, hc⟩ := frameTokenizer_run_count n (false :: rest) j 0 hj out hw
    have hdrop : input.drop (j + n) = false :: rest := by
      rw [← List.drop_drop, hw]
      simpa only [List.length_replicate] using
        (List.drop_left (l₁ := List.replicate n true) (l₂ := false :: rest))
    have hj₁ : j + n < input.length := by omega
    obtain ⟨hb, hr⟩ := List.cons_eq_cons.mp ((List.drop_eq_getElem_cons hj₁).symm.trans hdrop)
    let r := n - rest.length - 1
    have hmarks : rest.length + (r + 1) = n := by dsimp [r]; omega
    obtain ⟨hread, hrun⟩ := frameTokenizer_run_read_remaining rest [] (r + 1)
      (j + n + 1) hj₁ .empty out (by simpa using hr)
    simp only [hmarks, Nat.cast_add, Nat.cast_one] at hrun
    have hpos : j + n + 1 + rest.length = input.length := by omega
    have hcfg : frameTokenizerCfg (.some (.read (rest.foldl ProgramMarkerProbe.advance .empty)))
        (j + n + 1 + rest.length) hread (false :: List.replicate (r + 1) true) (↑r + 1 : ℤ)
        (out ++ rest.flatMap (fun b => [true, b])) =
      frameTokenizerCfg (input := input)
        (.some (.read (rest.foldl ProgramMarkerProbe.advance .empty))) input.length le_rfl
        (false :: List.replicate (r + 1) true) (↑r + 1 : ℤ)
        (out ++ rest.flatMap (fun b => [true, b])) := by simp only [frameTokenizerCfg, hpos]
    simp only [List.replicate_zero, Nat.cast_zero, zero_add] at hc
    refine ⟨(1 + n) + 1 + 2 * rest.length + 1, false :: List.replicate (r + 1) true,
      ↑r + 1, rest, by omega, ?_⟩
    rw [runFrom_succ, runFrom_add _ ((1 + n) + 1), runFrom_succ, runFrom_add _ 1,
      runFrom_one, frameTokenizer_step_init, hc, frameTokenizer_step_delimiter (j + n) hj₁ hb,
      hrun, hcfg, frameTokenizer_step_read_end]

/-- After a series of complete nonterminal frames, malformed input ends with a false status. -/
theorem frameTokenizer_run_badStream {input : List Bool} (ps : List (List Bool))
    (bad : List Bool) (j : ℕ) (hj : j ≤ input.length) (out : List Bool)
    (h : input.drop j = frameTokenizerWire ps ++ bad)
    (hmarker : ∀ p ∈ ps, p ≠ [true, false]) (hbad : bghsv2DecodeFrame bad = none) :
    ∃ (steps : ℕ) (marks : List Bool) (head : ℤ) (available : List Bool),
      steps ≤ 3 * (input.length - j) + 2 ∧
      frameTokenizerTM.runFrom (frameTokenizerCfg (.some .init) j hj [] 0 out) steps =
        frameTokenizerCfg none input.length le_rfl marks head
          (out ++ encList encBits ps ++ available.flatMap (fun b => [true, b]) ++ [false]) := by
  obtain ⟨hf, hrun⟩ := frameTokenizer_run_frames ps bad j hj out h hmarker
  have htail : input.drop (j + (frameTokenizerWire ps).length) = bad := by
    rw [← List.drop_drop, h]
    exact List.drop_left
  obtain ⟨steps, marks, head, available, ht, hr⟩ := frameTokenizer_run_badFrame
    (j + (frameTokenizerWire ps).length) hf (out ++ encList encBits ps) (htail ▸ hbad)
  have hc := frameTokenizerCost_le ps
  refine ⟨frameTokenizerCost ps + steps, marks, head, available, by omega, ?_⟩
  rw [runFrom_add, hrun, hr]

/-- Every raw stream reaches a program marker after ordinary frames, or reaches a malformed
frame (including an empty tail) before the marker. -/
theorem frameTokenizer_exists_split (bits : List Bool) :
    (∃ ps suffix, bits = frameTokenizerWire (ps ++ [[true, false]]) ++ suffix ∧
      ∀ p ∈ ps, p ≠ [true, false]) ∨
    (∃ ps bad, bits = frameTokenizerWire ps ++ bad ∧
      (∀ p ∈ ps, p ≠ [true, false]) ∧ bghsv2DecodeFrame bad = none) := by
  generalize hlength : bits.length = n
  induction n using Nat.strong_induction_on generalizing bits with
  | ind n ih =>
    cases hr : bghsv2DecodeFrame bits with
    | none => exact Or.inr ⟨[], bits, rfl, by simp, hr⟩
    | some fs =>
      obtain ⟨p, rest⟩ := fs
      have hprefix := bghsv2DecodeFrame_eq_some_iff.mp hr
      by_cases hp : p = [true, false]
      · subst p
        exact Or.inl ⟨[], rest, hprefix, by simp⟩
      · have hlen : rest.length < n := by
          have h := congrArg List.length hprefix
          simp only [List.length_append, frameTokenizerWire_frame_length] at h
          omega
        rcases ih rest.length hlen rest rfl with h | h
        · obtain ⟨qs, suf, hrest, hq⟩ := h
          refine Or.inl ⟨p :: qs, suf, ?_, ?_⟩
          · rw [hprefix, hrest]
            simp only [List.cons_append, frameTokenizerWire_cons, List.append_assoc]
          · intro q hm
            rcases List.mem_cons.mp hm with rfl | hm
            · exact hp
            · exact hq q hm
        · obtain ⟨qs, bad, hrest, hq, hbad⟩ := h
          refine Or.inr ⟨p :: qs, bad, ?_, ?_, hbad⟩
          · rw [hprefix, hrest, frameTokenizerWire_cons, List.append_assoc]
          · intro q hm
            rcases List.mem_cons.mp hm with rfl | hm
            · exact hp
            · exact hq q hm

/-- Every raw stream halts in linear time. Its final status bit indicates which wire stopping
condition was reached, and a successful read leaves all following bits untouched. -/
theorem frameTokenizer_run_total {input : List Bool} (j : ℕ) (hj : j ≤ input.length)
    (out : List Bool) :
    let final := frameTokenizerTM.runFrom (frameTokenizerCfg (.some .init) j hj [] 0 out)
      (3 * (input.length - j) + 10)
    final.state = none ∧
      ((∃ ps suffix, input.drop j = frameTokenizerWire (ps ++ [[true, false]]) ++ suffix ∧
        (∀ p ∈ ps, p ≠ [true, false]) ∧
        input.drop (final.inputPos.val - 1) = suffix ∧
        final.output = out ++ encList encBits (ps ++ [[true, false]]) ++ [true]) ∨
       (∃ (ps : List (List Bool)) (bad available : List Bool),
        input.drop j = frameTokenizerWire ps ++ bad ∧
        (∀ p ∈ ps, p ≠ [true, false]) ∧ bghsv2DecodeFrame bad = none ∧
        final.inputPos.val = input.length + 1 ∧
        final.output = out ++ encList encBits ps ++
          available.flatMap (fun b => [true, b]) ++ [false])) := by
  dsimp only
  rcases frameTokenizer_exists_split (input.drop j) with h | h
  · obtain ⟨ps, suffix, hr, hm⟩ := h
    obtain ⟨hk, htail, hrun⟩ := frameTokenizer_run_programFrames ps suffix j hj out hr hm
    have hlo := frameTokenizerCost_le ps
    have hlength : (frameTokenizerWire ps).length ≤ input.length - j := by
      have he := congrArg List.length hr
      simp only [frameTokenizerWire_append, List.length_drop, List.length_append] at he
      omega
    have hhalt : (frameTokenizerTM.runFrom (frameTokenizerCfg (.some .init) j hj [] 0 out)
        (frameTokenizerCost ps + 10)).state = none := by rw [hrun]; rfl
    rw [frameTokenizerTM.runFrom_eq_of_halt _ (by omega) hhalt, hrun]
    refine ⟨rfl, Or.inl ⟨ps, suffix, hr, hm, ?_, rfl⟩⟩
    simpa [frameTokenizerCfg] using htail
  · obtain ⟨ps, bad, hr, hm, hb⟩ := h
    obtain ⟨steps, marks, head, available, ht, hrun⟩ :=
      frameTokenizer_run_badStream ps bad j hj out hr hm hb
    have hhalt : (frameTokenizerTM.runFrom
        (frameTokenizerCfg (.some .init) j hj [] 0 out) steps).state = none := by rw [hrun]; rfl
    rw [frameTokenizerTM.runFrom_eq_of_halt _ (by omega) hhalt, hrun]
    exact ⟨rfl, Or.inr ⟨ps, bad, available, hr, hm, hb,
      by simp [frameTokenizerCfg, Nat.add_comm], rfl⟩⟩

end PCP.BGHSV05
