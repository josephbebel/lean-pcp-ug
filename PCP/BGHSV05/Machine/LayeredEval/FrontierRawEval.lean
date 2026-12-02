import PCP.BGHSV05.Machine.LayeredEval.FrontierRequestRouting
import PCP.BGHSV05.Machine.LayeredEval.FrontierPayloadEval

/-! Compose the raw tokenizer, request assembler, and native evaluator. -/

namespace PCP.BGHSV05

open Turing Turing.MultiTapeTM

theorem embed_routedWordsCfgAt {k k' : ℕ} {Symbol State : Type} {input : List Symbol}
    (e : Fin k ↪ Fin k') (p : Fin (input.length + 2)) (q : Option State)
    (v : Fin k → List Symbol) {ws ws' : Fin k' → List Symbol} (out : List Symbol)
    (h : ∀ j, ws' (e j) = v j) (hx : ∀ l ∉ Set.range e, ws' l = ws l) :
    embed e (wordsCfgAt input p q v out) (fun l => tapeOfList (ws l)) (fun _ => 0) =
      wordsCfgAt input p q ws' out := by
  refine Cfg.ext rfl rfl (funext fun l => ?_) (funext fun l => ?_) rfl
  · rcases hl : partialInv e l with _ | j
    · simp [embed, hl, wordsCfgAt, hx l fun ⟨j, hj⟩ => by simp [← hj] at hl]
    · simp [embed, wordsCfgAt, ← partialInv_eq_some e hl, h]
  · simp only [embed]
    cases partialInv e l <;> rfl

theorem transformsTapesAt_extendRoutedTapes {k k' : ℕ} {Symbol State : Type}
    {tm : MultiTapeTM k Symbol State}
    {P : (input : List Symbol) → Fin (input.length + 2) → (Fin k → List Symbol) → Prop}
    {Q : (input : List Symbol) → Fin (input.length + 2) → (Fin k → List Symbol) →
      Fin (input.length + 2) → (Fin k → List Symbol) → List Symbol → Prop} {t s : ℕ}
    (h : TransformsTapesAt tm P Q t s) (e : Fin k ↪ Fin k') :
    TransformsTapesAt (tm.extendTapes e)
      (fun input p ws => P input p fun j => ws (e j))
      (fun input p ws p' ws' emitted =>
        Q input p (fun j => ws (e j)) p' (fun j => ws' (e j)) emitted ∧
        ∀ l ∉ Set.range e, ws' l = ws l)
      t (s + (k' - k)) := by
  intro input p ws out hP
  obtain ⟨p', v, emitted, hrun, hQ, hspace⟩ := h input p (fun j => ws (e j)) out hP
  let ws' : Fin k' → List Symbol := fun l => (partialInv e l).elim (ws l) v
  have hv : ∀ j, ws' (e j) = v j := by simp [ws']
  have hx : ∀ l ∉ Set.range e, ws' l = ws l := fun l hl => by simp [ws', partialInv_eq_none e hl]
  let rp := MultiTapeNTM.RunPath.ofDeterministic tm
    (wordsCfgAt input p (some tm.q₀) (fun j => ws (e j)) out) t
  let rq := rp.map (embedHom tm e (fun l => tapeOfList (ws l)) (fun _ => 0))
  have hhead : rq.head = wordsCfgAt input p (some (tm.extendTapes e).q₀) ws out := by
    simp only [rq, RelSeries.head_map, rp, embedHom_apply, extendTapes_q₀]
    exact embed_routedWordsCfgAt e p (some tm.q₀) (fun j => ws (e j)) out (fun _ => rfl) fun _ _ => rfl
  have hlast : rq.last = wordsCfgAt input p' none ws' (out ++ emitted) := by
    have hl : rp.last = wordsCfgAt input p' none v (out ++ emitted) :=
      (runPath_last_eq_runFrom rp).trans hrun
    simp only [rq, RelSeries.last_map, hl, embedHom_apply]
    exact embed_routedWordsCfgAt e p' none v (out ++ emitted) hv hx
  have ht : rq.length = t := rfl
  refine ⟨p', ws', emitted, ?_, ⟨by simpa only [hv] using hQ, hx⟩, ?_⟩
  · rw [← hhead, ← ht, ← runPath_last_eq_runFrom rq, hlast]
  · have hs : rq.space ≤ s + (k' - k) :=
      (space_map_embedHom_le ..).trans (Nat.add_le_add_right hspace _)
    rw [← hhead, ← ht]
    refine (MultiTapeNTM.RunPath.space_le_of_subset ?_).trans hs
    rintro _ ⟨n, rfl⟩
    rw [runPath_apply_eq_runFrom]
    change (tm.extendTapes e).runFrom rq.head n.val ∈ rq
    exact ⟨⟨n.val, n.isLt⟩, runPath_apply_eq_runFrom rq ⟨n.val, n.isLt⟩⟩

def frontierRawRequestEncoding : (LayeredProgram × List Bool) ↪ List Bool where
  toFun x := encodeRequest x.1 x.2
  inj' := by
    intro x y h
    have hh := congrArg decodeRequest h
    simpa only [decodeRequest_encode, Option.some.injEq, Prod.eta] using hh

def frontierRoutedRequest (x : LayeredProgram × List Bool) : List Bool × List Bool :=
  (x.2, encList encBits (parserProgramPayloads x.1) ++ [true])

theorem frontierRoutedRequest_wire (x : LayeredProgram × List Bool) :
    frontierRoutedOutputEncoding (frontierRoutedPayload (frontierRoutedRequest x)) =
      frontierPayloadRequestEncoding x := by
  rw [frontierRoutedRequest, frontierRoutedPayload_wire]
  rw [show frameTokenizerWire (parserProgramPayloads x.1) =
    (x.1.map encodeLayer).flatten ++ progTerm from parserProgramPayloads_wire x.1]
  rfl

def frontierRoutedRequestEncoding : (LayeredProgram × List Bool) ↪ List Bool where
  toFun x := frontierRoutedEncoding (frontierRoutedRequest x)
  inj' := by
    intro x y h
    change frontierRoutedEncoding (frontierRoutedRequest x) =
      frontierRoutedEncoding (frontierRoutedRequest y) at h
    have hp := frontierRoutedEncoding.injective h
    apply frontierPayloadRequestEncoding.injective
    rw [← frontierRoutedRequest_wire x, ← frontierRoutedRequest_wire y, hp]

theorem computableInO_frontierNormalizeRoutedRequest :
    ComputableInO (fun x : LayeredProgram × List Bool => x)
      frontierRoutedRequestEncoding frontierPayloadRequestEncoding
      (fun x => (frontierRoutedRequestEncoding x).length)
      (fun x => (frontierRoutedRequestEncoding x).length) := by
  obtain ⟨c, ⟨k, Q, hQ, M, hM⟩, hlen⟩ := computableInO_frontierRoutedPayload
  refine ⟨c, ⟨k, Q, hQ, M, fun x => ?_⟩, fun x => ?_⟩
  · rw [← frontierRoutedRequest_wire]
    exact hM (frontierRoutedRequest x)
  · rw [← frontierRoutedRequest_wire]
    exact hlen (frontierRoutedRequest x)

theorem frontierRoutedRequestEncoding_length (x : LayeredProgram × List Bool) :
    (frontierRoutedRequestEncoding x).length ≤ 2 * (frontierRawRequestEncoding x).length + 2 := by
  change (encPair encBits encBits (frontierRoutedRequest x)).length ≤
    2 * (encodeRequest x.1 x.2).length + 2
  have hwire : (encList encBits (parserProgramPayloads x.1)).length =
      ((x.1.map encodeLayer).flatten ++ progTerm).length := by
    rw [← frameTokenizerWire_length_eq_encList]
    exact congrArg List.length (parserProgramPayloads_wire x.1)
  simp only [frontierRoutedRequest, length_encPair, encBits_apply, List.length_append,
    List.length_singleton, encodeRequest] at hwire ⊢
  omega

theorem frameTokenizerPhase_finite : Finite FrameTokenizerPhase := by
  let fe : ProgramMarkerProbe → Fin 4
    | .empty => 0
    | .first => 1
    | .seen => 2
    | .other => 3
  let _ : Finite ProgramMarkerProbe := Finite.of_injective fe (by
    intro a b h
    cases a <;> cases b <;> simp_all [fe])
  let encode : FrameTokenizerPhase → Option (Option (Option
    (ProgramMarkerProbe ⊕ (ProgramMarkerProbe × Bool))))
    | .init => none
    | .count => some none
    | .report => some (some none)
    | .read p => some (some (some (.inl p)))
    | .emitBit p b => some (some (some (.inr (p, b))))
  apply Finite.of_injective encode
  intro a b h
  cases a <;> cases b <;> simp_all [encode]

/-- Scan a canonical raw input into the two readable words, then emit their serialized pair. -/
theorem computableInO_frontierRouteRawRequest :
    ComputableInO (fun x : LayeredProgram × List Bool => x)
      frontierRawRequestEncoding frontierRoutedRequestEncoding
      (fun x => (frontierRawRequestEncoding x).length)
      (fun x => (frontierRawRequestEncoding x).length) := by
  obtain ⟨k, State, hState, pack, c, hpack⟩ := transformsTapesAt_packRoutedWords
  let _ : Finite State := hState
  let _ : Finite FrameTokenizerPhase := frameTokenizerPhase_finite
  let e : Fin 2 ↪ Fin (k + 4) := Fin.castLEEmb (by omega)
  let scan := (frameTokenizerTM.seq (appendRead evaluatorSuffixReader (0 : Fin 1))).outputToWord
  let machine := (scan.extendTapes e).seq pack
  refine ⟨3 * c + k + 40, ⟨k + 4, _, inferInstance, machine, fun x => ?_⟩, ?_⟩
  · let input := frontierRawRequestEncoding x
    let p := frontierRoutedRequest x
    let ps := x.1.flatMap parserLayerPayloads
    have hmarker : ∀ a ∈ ps, a ≠ [true, false] := by
      intro a ha
      obtain ⟨layer, _, hl⟩ := List.mem_flatMap.mp ha
      exact parserLayerPayloads_noProgramMarker layer a hl
    have hwire : frameTokenizerWire (ps ++ [[true, false]]) ++ x.2 = input :=
      congrArg (· ++ x.2) (parserProgramPayloads_wire x.1)
    have htokens : p.2 = encList encBits (ps ++ [[true, false]]) ++ [true] := rfl
    have hscan := transformsTapesAt_tokenizeWithSuffixOnTapes ps hmarker x.2
    simp only [hwire, ← htokens] at hscan
    have hs := (transformsTapesAt_extendRoutedTapes hscan e).imp
      (P' := fun src q ws => src = input ∧ q.val = 1 ∧ ws = fun _ => [])
      (Q' := fun src _ _ q ws out => src = input ∧ q.val = input.length + 1 ∧
        ws = routedWords k p ∧ out = [])
      (fun _ _ _ h => ⟨h.1, h.2.1, by rw [h.2.2]⟩) ?_ le_rfl le_rfl
    · have hr := (hs.seq_eq (hpack input (input.length + 1) p))
      have hin := frontierRoutedRequestEncoding_length x
      change (frontierRoutedEncoding p).length ≤ 2 * input.length + 2 at hin
      have prefixLen : (frameTokenizerWire ps).length + x.2.length ≤ input.length := by
        rw [← hwire, frameTokenizerWire_append, List.length_append, List.length_append]
        omega
      have tokenLen : p.2.length + x.2.length = input.length + 1 := by
        rw [← hwire, htokens, List.length_append, List.length_append, List.length_singleton,
          frameTokenizerWire_length_eq_encList]
        omega
      obtain ⟨q, ws, out, heval, ⟨_, _, _, hout⟩, hspace⟩ :=
        hr input 1 (fun _ => []) [] ⟨rfl, rfl, rfl⟩
      let t := 3 * (frameTokenizerWire ps).length + 10 + (2 * x.2.length + 4) +
        p.2.length + 2 + c * ((frontierRoutedEncoding p).length + 1)
      let r := MultiTapeNTM.RunPath.ofDeterministic machine
        (wordsCfgAt input 1 (some machine.q₀) (fun _ => []) []) t
      have hlast : r.last = wordsCfgAt input q none ws ([] ++ out) :=
        (runPath_last_eq_runFrom r).trans heval
      refine computesInTimeAndSpace_iff_exists_runPath.mpr
        ⟨r, by rw [initCfg_eq_wordsCfg]; rfl, ?_, ?_, ?_, ?_⟩
      · rw [hlast]
        rfl
      · rw [hlast, hout]
        rfl
      · have hmul := Nat.mul_le_mul_left c (show
          (frontierRoutedEncoding p).length + 1 ≤ 3 * (input.length + 1) by omega)
        change 3 * (frameTokenizerWire ps).length + 10 + (2 * x.2.length + 4) +
          p.2.length + 2 + c * ((frontierRoutedEncoding p).length + 1) ≤ _
        change _ ≤ (3 * c + k + 40) * (input.length + 1)
        nlinarith
      · refine hspace.trans ?_
        have hmul := Nat.mul_le_mul_left c (show
          (frontierRoutedEncoding p).length + 1 ≤ 3 * (input.length + 1) by omega)
        have hsub : k + 4 - 2 = k + 2 := by omega
        rw [hsub]
        change _ ≤ (3 * c + k + 40) * (input.length + 1)
        nlinarith
    · rintro _ _ ws _ ws' _ ⟨_, _, rfl⟩ ⟨⟨hi, hpos, h₀, h₁, he⟩, hext⟩
      refine ⟨hi, hpos, funext fun j => ?_, he⟩
      dsimp [routedWords]
      split
      · rename_i hj
        have h : j = e 0 := Fin.ext hj
        subst j
        exact h₀
      · rename_i hn
        split
        · rename_i hj
          have h : j = e 1 := Fin.ext hj
          subst j
          exact h₁
        · rename_i hn'
          refine hext j ?_
          rintro ⟨i, rfl⟩
          fin_cases i
          · exact hn rfl
          · exact hn' rfl
  · intro x
    have h := frontierRoutedRequestEncoding_length x
    nlinarith

/-- Normalize canonical raw input into the payload evaluator's input encoding. -/
theorem computableInO_frontierPrepareRawRequest :
    ComputableInO (fun x : LayeredProgram × List Bool => x)
      frontierRawRequestEncoding frontierPayloadRequestEncoding
      (fun x => (frontierRawRequestEncoding x).length)
      (fun x => (frontierRawRequestEncoding x).length) := by
  have h := computableInO_frontierNormalizeRoutedRequest.comp' computableInO_frontierRouteRawRequest
  exact h.mono 3 (fun x => by have := frontierRoutedRequestEncoding_length x; omega)
    (fun x => by have := frontierRoutedRequestEncoding_length x; omega)

/-- Evaluate a canonical request using only CSLib Frontier machine stages. -/
theorem computableInO_frontierEvalRawRequest :
    ∃ g dv dr a b c d e K : ℕ,
      ComputableInO (fun x : LayeredProgram × List Bool => x.1.eval x.2)
        frontierRawRequestEncoding encBits
        (fun x => (frontierRawRequestEncoding x).length +
          ((frontierPayloadRequestEncoding x).length +
            ((frontierParsedRequestEncoding x).length +
              frontierLayerLoopBudget g dv dr a b c d e K (frontierDecodedRequest x))))
        (fun x => (frontierRawRequestEncoding x).length +
          ((frontierPayloadRequestEncoding x).length +
            ((frontierParsedRequestEncoding x).length +
              frontierLayerLoopBudget g dv dr a b c d e K (frontierDecodedRequest x)))) := by
  obtain ⟨g, dv, dr, a, b, c, d, e, K, h⟩ := computableInO_frontierEvalPayloadRequest
  exact ⟨g, dv, dr, a, b, c, d, e, K, h.comp' computableInO_frontierPrepareRawRequest⟩

end PCP.BGHSV05
