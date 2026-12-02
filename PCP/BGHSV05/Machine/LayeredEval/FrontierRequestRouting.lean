import PCP.BGHSV05.Machine.LayeredEval.FrontierRequestState
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists

/-! Route the tokenizer's output to a readable tape while preserving the value suffix. -/

namespace PCP.BGHSV05

open Turing Turing.MultiTapeTM

/-- Output redirection with an arbitrary input cursor and retained work words. -/
theorem transformsTapesAt_outputToWord {k : ℕ} {Symbol State : Type}
    {machine : MultiTapeTM k Symbol State} {t s : ℕ} {word : List Symbol}
    {P : (input : List Symbol) → Fin (input.length + 2) → (Fin k → List Symbol) → Prop}
    {Q : (input : List Symbol) → Fin (input.length + 2) → (Fin k → List Symbol) →
      Fin (input.length + 2) → (Fin k → List Symbol) → Prop}
    (h : TransformsTapesAt machine P (fun input p ws p' ws' e =>
      Q input p ws p' ws' ∧ e = word) t s) :
    TransformsTapesAt machine.outputToWord
      (fun input p ws => P input p (fun i => ws i.castSucc) ∧ ws (Fin.last k) = [])
      (fun input p ws p' ws' e =>
        Q input p (fun i => ws i.castSucc) p' (fun i => ws' i.castSucc) ∧
          ws' (Fin.last k) = word ∧ e = [])
      (t + word.length + 2) (s + 2 * word.length + k + 4) := by
  intro input p ws out hp
  obtain ⟨p', ws', emitted, hrun, ⟨hQ, he⟩, hspace⟩ :=
    h input p (fun i => ws i.castSucc) [] hp.1
  subst emitted
  let a := MultiTapeNTM.RunPath.ofDeterministic machine
    (wordsCfgAt input p (some machine.q₀) (fun i => ws i.castSucc) []) t
  let a' := a.map (outCfgHom machine)
  have ha' : a'.last = outCfg (wordsCfgAt input p' none ws' word) := by
    simp [a', a, hrun]
  have hsa : a'.space ≤ s + (word.length + 1) := by
    have ha : a.last = wordsCfgAt input p' none ws' word := by simpa [a] using hrun
    have hs := space_map_outCfgHom_le machine a
    rw [ha] at hs
    exact hs.trans (Nat.add_le_add_right hspace _)
  let rewind := rewindWork Symbol
  let cfg := outCfg (wordsCfgAt input p' (some rewind.q₀) ws' word)
  let b := MultiTapeNTM.RunPath.ofDeterministic rewind (oneTapeCfg (Fin.last k) cfg)
    (word.length + 2)
  let b' := b.map (embedHom rewind (tapeEmb (Fin.last k)) cfg.workTapes cfg.workTapePos)
  have hbhead : b'.head = cfg := embed_oneTapeCfg _ cfg
  have hblast : b'.last = wordsCfgAt input p' none (Fin.lastCases word ws') [] := by
    have hc : oneTapeCfg (Fin.last k) cfg =
        ⟨some rewind.q₀, p', (fun _ => tapeOfList word), (fun _ => (word.length : ℤ)), []⟩ := by
      tm_step [oneTapeCfg, cfg, wordsCfgAt]
    change embed _ (rewind.runFrom (oneTapeCfg _ cfg) (word.length + 2)) _ _ = _
    rw [hc, runFrom_rewindWork_none _ _ _ rfl le_rfl, embed_tapeEmb]
    tm_step [cfg, wordsCfgAt, outCfg]
  have hsb : b'.space ≤ word.length + k + 3 := by
    have hb : b.space ≤ 1 * (word.length + 2 + 1) := b.space_le_mul_time_add_one
    exact (space_map_embedHom_le ..).trans (by omega)
  obtain ⟨r, hrhead, hrlast, hrtime, hrspace, _⟩ := exists_runPath_seq (p₀ := a') (p₁ := b')
    (by rw [ha']; rfl) (by rw [hbhead, ha']; rfl)
  have hrh : r.head = wordsCfgAt input p (some machine.outputToWord.q₀) ws [] := by
    simp only [hrhead, a', RelSeries.head_map, outCfgHom_apply]
    change (outCfg (wordsCfgAt input p (some machine.q₀) (fun i => ws i.castSucc) [])).mapState
      (handOver rewind.q₀) = _
    have hw : Fin.lastCases ([] : List Symbol) (fun i => ws i.castSucc) = ws := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using hp.2.symm
      · simp
    have hc : outCfg (wordsCfgAt input p (some machine.q₀) (fun i => ws i.castSucc) []) =
        wordsCfgAt input p (some machine.q₀) ws [] := by
      rw [← hw]
      tm_step [wordsCfgAt, outCfg]
    rw [hc]
    rfl
  have hrt : r.time ≤ t + word.length + 2 := by
    have hat : a'.time = t := rfl
    have hbt : b'.time = word.length + 2 := rfl
    change r.time ≤ a'.time + b'.time at hrtime
    omega
  let r' := r.map (machine.outputToWord.prependOutputHom out)
  have hr'h : r'.head = wordsCfgAt input p (some machine.outputToWord.q₀) ws out := by
    rw [show r'.head = (r.head).prependOutput out from rfl, hrh]
    simp [Cfg.prependOutput, wordsCfgAt]
  have hr'l : r'.last = wordsCfgAt input p' none (Fin.lastCases word ws') out := by
    rw [show r'.last = (r.last).prependOutput out from rfl, hrlast, hblast]
    simp [Cfg.prependOutput, wordsCfgAt, Cfg.mapState]
  have hr't : r'.time ≤ t + word.length + 2 := hrt
  have hr's : r'.space = r.space := rfl
  have hrun' : machine.outputToWord.runFrom r'.head r'.time =
      wordsCfgAt input p' none (Fin.lastCases word ws') out := by
    have hl := congrArg (fun (path : machine.outputToWord.RunPath input) => path.last)
      r'.eq_ofDeterministic
    simpa only [hr'l, MultiTapeNTM.RunPath.last_ofDeterministic] using hl.symm
  have hhalt : (machine.outputToWord.runFrom r'.head r'.time).Halted := by rw [hrun']; rfl
  refine ⟨p', Fin.lastCases word ws', [], ?_,
    ⟨by simpa using hQ, by simp, rfl⟩, ?_⟩
  · rw [List.append_nil, ← hr'h, runFrom_eq_of_halt _ _ hr't hhalt, hrun']
  · rw [← hr'h, space_eq_of_halt _ hr't hhalt, ← r'.eq_ofDeterministic, hr's]
    omega

theorem transformsTapesAt_tokenizeWithSuffixOnTapes (ps : List (List Bool))
    (hmarker : ∀ p ∈ ps, p ≠ [true, false]) (suffix : List Bool) :
    let x := frameTokenizerWire (ps ++ [[true, false]]) ++ suffix
    let tokens := encList encBits (ps ++ [[true, false]]) ++ [true]
    TransformsTapesAt ((frameTokenizerTM.seq (appendRead evaluatorSuffixReader (0 : Fin 1))).outputToWord)
      (fun input p ws => input = x ∧ p.val = 1 ∧ ws = (fun _ => []))
      (fun input _ _ p' ws' e => input = x ∧ p'.val = x.length + 1 ∧
        ws' 0 = suffix ∧ ws' 1 = tokens ∧ e = [])
      ((3 * (frameTokenizerWire ps).length + 10) + (2 * suffix.length + 4) + tokens.length + 2)
      ((3 * (frameTokenizerWire ps).length + 11) + (suffix.length + 2) + 2 * tokens.length + 1 + 4) := by
  intro x tokens
  have h := transformsTapesAt_outputToWord
    (word := tokens) (Q := fun input _ _ p' ws' =>
      input = x ∧ p'.val = x.length + 1 ∧ ws' = (fun _ => suffix))
    ((transformsTapesAt_tokenizeWithSuffix ps hmarker suffix).imp (fun _ _ _ h => h)
      (fun _ _ _ _ _ _ _ ⟨hx, hp, hws, he⟩ => ⟨⟨hx, hp, hws⟩, he⟩) le_rfl le_rfl)
  refine h.imp ?_ ?_ le_rfl le_rfl
  · rintro _ _ _ ⟨hx, hp, rfl⟩
    exact ⟨⟨hx, hp, rfl⟩, rfl⟩
  · rintro _ _ _ _ _ _ _ ⟨⟨hx, hp, hws⟩, htoken, he⟩
    exact ⟨hx, hp, congrFun hws 0, htoken, he⟩

theorem frameTokenizerWire_length_eq_encList (ps : List (List Bool)) :
    (frameTokenizerWire ps).length = (encList encBits ps).length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [frameTokenizerWire_cons, encList_cons, List.length_append, List.length_append,
      frameTokenizerWire_frame_length, length_frame, encBits_apply, ih]

def frontierRoutedPayload (p : List Bool × List Bool) : FrontierLayerState × List Bool :=
  ((bodyWidth (p.2.length + p.1.length - 1), p.1), p.2.dropLast)

abbrev frontierRoutedEncoding := encPair encBits encBits
abbrev frontierRoutedOutputEncoding := encPair frontierLayerStateEncoding encBits

/-- Recover the request width from the two routed words and remove the tokenizer status bit. -/
theorem computableInO_frontierRoutedPayload :
    ComputableInO frontierRoutedPayload frontierRoutedEncoding frontierRoutedOutputEncoding
      (fun p => (frontierRoutedEncoding p).length) (fun p => (frontierRoutedEncoding p).length) := by
  let a := ComputableInDegree.fst encBits encBits
  let b := ComputableInDegree.snd encBits encBits
  have hb := b.inO_one.bitsLengthUnary'.computableInDegree .self .self le_rfl
  have ha := a.inO_one.bitsLengthUnary'.computableInDegree .self .self le_rfl
  have hlen := ComputableInDegree.unaryAdd hb ha
    (show max 1 1 ≤ 1 by decide) (show max 1 1 ≤ 1 by decide)
  have hw : ComputableInO bodyWidth encUnary encUnary
      (fun n => (encUnary n).length) (fun n => (encUnary n).length) := by
    simpa only [encUnary_apply, List.length_replicate] using computableInO_bodyWidth
  have hwidth := hw.comp_linear (ComputableInO.unaryPred'.comp_linear hlen.inO_one)
  have hfields := (hwidth.prod a.inO_one).prod (ComputableInDegree.bitsDropLast.inO_one.comp_linear
    b.inO_one)
  refine (hfields.of_enc_eq (g := frontierRoutedPayload) (encC := frontierRoutedOutputEncoding)
    (fun _ => rfl)).mono 3 (fun _ => ?_) (fun _ => ?_)
  all_goals unfold frontierRoutedEncoding; omega

theorem frontierRoutedPayload_wire (ps : List (List Bool)) (suffix : List Bool) :
    frontierRoutedPayload (suffix, encList encBits ps ++ [true]) =
      ((bodyWidth ((frameTokenizerWire ps ++ suffix).length), suffix), encList encBits ps) := by
  simp [frontierRoutedPayload, List.length_append, frameTokenizerWire_length_eq_encList]

/-- Read a work word with a tidy machine while retaining every work word. -/
theorem transformsTapes_emitFromWord {k K : ℕ} {State : Type}
    {machine : MultiTapeTM k Bool State} {w y : List Bool} {t s : ℕ}
    (h : machine.ComputesTidilyInTimeAndSpace w y t s) (e : Fin (k + 2) ↪ Fin K) :
    TransformsTapes ((machine.inputFromWord true).extendTapes e)
      (fun _ ws => ws (e (Fin.natAdd k 0)) = w ∧
        ∀ j, j ≠ Fin.natAdd k 0 → ws (e j) = [])
      (fun _ ws ws' out => ws' = ws ∧ out = y)
      (t + 4) (s + 2 * (w.length + 2) + 2 * k + 8 + (K - (k + 2))) := by
  refine ((h.inputFromWord true).extendTapes e).imp ?_ ?_ le_rfl le_rfl
  · intro _ ws ⟨hword, hblank⟩
    refine ⟨trivial, funext fun j => ?_⟩
    by_cases hj : j = Fin.natAdd k 0
    · simpa [hj] using hword
    · simpa [Function.update_of_ne hj] using hblank j hj
  · intro _ ws ws' _ ⟨hword, hblank⟩ ⟨⟨hselected, hout⟩, hunselected⟩
    refine ⟨funext fun j => ?_, hout⟩
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      have hi := congrFun hselected i
      by_cases hs : i = Fin.natAdd k 0
      · simpa [hs, hword] using hi
      · simpa [Function.update_of_ne hs] using hi
    · exact hunselected j hj

abbrev routeSuffixScratchTapes (k : ℕ) : Fin (k + 2) ↪ Fin (k + 4) :=
  (Fin.natAddEmb 2).trans (Fin.castLEEmb (by omega))

noncomputable def routeSuffixFrameTapes (k : ℕ) : Fin (k + 2) ↪ Fin (k + 4) :=
  (routeSuffixScratchTapes k).trans
    (Equiv.swap (routeSuffixScratchTapes k (Fin.natAdd k 0)) 0).toEmbedding

theorem routeSuffixFrameTapes_input (k : ℕ) :
    routeSuffixFrameTapes k (Fin.natAdd k 0) = 0 := Equiv.swap_apply_left _ _

theorem routeSuffixFrameTapes_other (k : ℕ) (j : Fin (k + 2)) (hj : j ≠ Fin.natAdd k 0) :
    2 ≤ (routeSuffixFrameTapes k j).val := by
  have h₀ : routeSuffixScratchTapes k j ≠ 0 := by
    intro he
    have hv := congrArg Fin.val he
    change 2 + j.val = 0 at hv
    omega
  have h₁ : routeSuffixScratchTapes k j ≠ routeSuffixScratchTapes k (Fin.natAdd k 0) :=
    fun he => hj ((routeSuffixScratchTapes k).injective he)
  change 2 ≤ (Equiv.swap (routeSuffixScratchTapes k (Fin.natAdd k 0)) 0
    (routeSuffixScratchTapes k j)).val
  rw [Equiv.swap_apply_of_ne_of_ne h₁ h₀]
  change 2 ≤ 2 + j.val
  omega

def routedWords (k : ℕ) (p : List Bool × List Bool) : Fin (k + 4) → List Bool :=
  fun i => if i.val = 0 then p.1 else if i.val = 1 then p.2 else []

/-- Serialize the two routed words as one pair. The caller can redirect this stream to a
work tape for the width computation and payload evaluator. -/
theorem transformsTapesAt_packRoutedWords :
    ∃ (k : ℕ) (State : Type), ∃ _ : Finite State, ∃ (machine : MultiTapeTM (k + 4) Bool State) (c : ℕ),
      ∀ (x : List Bool) (pos : ℕ) (p : List Bool × List Bool),
        TransformsTapesAt machine
          (fun input q ws => input = x ∧ q.val = pos ∧ ws = routedWords k p)
          (fun input _ _ q ws e => input = x ∧ q.val = pos ∧ ws = routedWords k p ∧
            e = frontierRoutedEncoding p)
          (c * ((frontierRoutedEncoding p).length + 1))
          (c * ((frontierRoutedEncoding p).length + 1)) := by
  have hframe : ComputableInDegree (fun w : List Bool => w) encBits (encFramed encBits) 1 1 :=
    .of_frame fun _ => rfl
  obtain ⟨c, ⟨k, State, _, machine, hmachine⟩, _⟩ :=
    Internal.NormalForm.inO hframe.inO_one
  let A := routeSuffixFrameTapes k
  let B : Fin 2 ↪ Fin (k + 4) := (Fin.natAddEmb 1).trans (Fin.castLEEmb (by omega))
  refine ⟨k, _, inferInstance,
    (((machine.inputFromWord true).extendTapes A).seq (emitWord B true)).freezeInput,
    2 * c + 4 * k + 40, ?_⟩
  intro x pos p
  have h₁ := (transformsTapes_emitFromWord (hmachine p.1) A).imp
    (P' := fun _ ws => ws = routedWords k p)
    (Q' := fun _ _ ws' e => ws' = routedWords k p ∧ e = frame p.1)
    ?_ (fun _ _ _ _ hws ⟨h', he⟩ => ⟨h'.trans hws, he⟩) le_rfl le_rfl
  · have h₂ := (transformsTapes_emitWord B true p.2).imp
      (P' := fun _ ws => ws = routedWords k p)
      (Q' := fun _ _ ws' e => ws' = routedWords k p ∧ e = p.2)
      (by rintro _ _ rfl; constructor <;> rfl)
      (fun _ _ _ _ hws ⟨h', he⟩ => ⟨h'.trans hws, he⟩) le_rfl le_rfl
    have hscratch : k + 4 - (k + 2) = 2 := by omega
    refine ((h₁.seq_eq h₂).freezeInput_eq x pos).imp (fun _ _ _ h => h)
      (fun _ _ _ _ _ _ _ ⟨hx, hpos, hws, he⟩ => ⟨hx, hpos, hws, he⟩) ?_ ?_
    all_goals
      simp only [frontierRoutedEncoding, length_encPair, encBits_apply]
      try rw [hscratch]
      nlinarith
  · rintro _ _ rfl
    refine ⟨?_, fun j hj => ?_⟩
    · simp [A, routeSuffixFrameTapes_input, routedWords]
    · have hi := routeSuffixFrameTapes_other k j hj
      change 2 ≤ (A j).val at hi
      simp [routedWords, show (A j).val ≠ 0 by omega, show (A j).val ≠ 1 by omega]

end PCP.BGHSV05
