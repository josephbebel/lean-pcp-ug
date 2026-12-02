import PCP.BGHSV05.Machine.LayeredEval.FrontierParse

/-! Linear-time callbacks for the evaluator's framed-field parser. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM

theorem computableInO_parserNatEqConst (c : ℕ) :
    ComputableInO (fun n : ℕ => decide (n = c)) encNat encBool
      (fun n => (encNat n).length) (fun n => (encNat n).length) := by
  have hcopy : ComputableInO (fun n : ℕ => encNat n) encNat encBits
      (fun n => (encNat n).length) (fun n => (encNat n).length) := .of_eq fun _ => rfl
  have h := computableInO_eccCompareBits.comp_linear (hcopy.prod (ComputableInO.const (encNat c)))
  refine (h.of_enc_eq fun n => ?_).mono 2 (fun n => by omega) (fun n => by omega)
  have he : encNat n = encNat c ↔ n = c := encNat.injective.eq_iff
  simp [Function.comp_apply, he, -encNat_apply]

/-- Comparison against a fixed parser constant has linear cost even on overlong numerals. -/
theorem computableInO_parserNatLtConst (c : ℕ) :
    ComputableInO (fun n : ℕ => decide (n < c)) encNat encBool
      (fun n => (encNat n).length) (fun n => (encNat n).length) := by
  induction c with
  | zero => exact (ComputableInO.const (encMid := encBool) false).of_enc_eq fun n => by simp
  | succ c ih =>
    have h := ih.or' (computableInO_parserNatEqConst c)
    refine (h.of_enc_eq fun n => ?_).mono 2 (fun n => by omega) (fun n => by omega)
    have he : n < c + 1 ↔ n < c ∨ n = c := by omega
    simp [he]

theorem computableInO_parserLtConstOf {α : Type} {E : α ↪ List Bool}
    {f : α → ℕ} {T S : α → ℕ} (h : ComputableInO f E encNat T S) (c : ℕ) :
    ComputableInO (fun p => decide (f p < c)) E encBool T S :=
  (computableInO_parserNatLtConst c).comp_linear h

theorem computableInO_parserRoundBase :
    let len := fun p : ParserRound => (parserRoundEncoding p).length
    ComputableInO parserFieldValue parserRoundEncoding encNat len len ∧
    ComputableInO parserOrdinary parserRoundEncoding encBool len len ∧
    ComputableInO parserMarkerIsLayer parserRoundEncoding encBool len len := by
  open ComputableInO in
  let len := fun p : ParserRound => (parserRoundEncoding p).length
  have hp : ComputableInO Prod.snd parserRoundEncoding evaluatorPayloadEncoding len len :=
    snd parserRecordEncoding evaluatorPayloadEncoding
  have hval := hp.optionGetD (0, false)
  have hv : ComputableInO parserFieldValue parserRoundEncoding encNat len len :=
    hval.fst'.of_enc_eq fun _ => rfl
  have ho := hp.optionIsSome.and' hval.snd'.not'
  have hl := hval.snd'.and' (computableInO_parserLtConstOf hv 1)
  exact ⟨hv, (ho.of_enc_eq fun _ => rfl).mono 2
    (fun _ => by dsimp [len]; omega) (fun _ => by dsimp [len]; omega),
    (hl.of_enc_eq fun _ => rfl).mono 2
    (fun _ => by dsimp [len]; omega) (fun _ => by dsimp [len]; omega)⟩

theorem computableInO_parserFieldNext :
    let len := fun p : ParserRound => (parserRoundEncoding p).length
    ComputableInO parserFieldNext parserRoundEncoding parserRecordEncoding len len := by
  open ComputableInO in
  obtain ⟨hv, ho, hl⟩ := computableInO_parserRoundBase
  have hs := fst parserRecordEncoding evaluatorPayloadEncoding
  have hphase := hs.fst'
  have htag := hs.snd'.fst'
  have h₁ := computableInO_parserLtConstOf hphase 1
  have h₂ := computableInO_parserLtConstOf hphase 2
  have h₃ := computableInO_parserLtConstOf hphase 3
  have htagRange := computableInO_parserLtConstOf hv 5
  have hdead := const (encIn := parserRoundEncoding) (encMid := parserRecordEncoding) (3, 0, 0)
  have hstart := const (encIn := parserRoundEncoding) (encMid := parserRecordEncoding) (0, 0, 0)
  have hstartTag := (const (encMid := encNat) 1).prod (hv.prod (const (encMid := encNat) 0))
  have hstartArg := (const (encMid := encNat) 2).prod (htag.prod hv)
  have hnum := h₁.iteDecide (htagRange.iteDecide hstartTag hdead)
    (h₂.iteDecide hstartArg (h₃.iteDecide hstart hdead))
  have hm := h₁.and' hl
  refine ((ho.ite hnum (hm.ite hstart hdead)).of_enc_eq fun p => ?_).mono
    8 (fun p => ?_) (fun p => ?_)
  · by_cases hp : p.1.1 < 1 <;> simp [parserFieldNext, parserNumericNext, hp]
  all_goals unfold parserRoundEncoding; split_ifs <;> omega

theorem computableInO_parserFieldEmit :
    let len := fun p : ParserRound => (parserRoundEncoding p).length
    ComputableInO parserFieldEmit parserRoundEncoding (encList parserRecordEncoding) len len := by
  open ComputableInO in
  obtain ⟨hv, ho, hl⟩ := computableInO_parserRoundBase
  have hs := fst parserRecordEncoding evaluatorPayloadEncoding
  have hphase := hs.fst'
  have htag := hs.snd'.fst'
  have ha := hs.snd'.snd'
  have h₁ := computableInO_parserLtConstOf hphase 1
  have h₂ := computableInO_parserLtConstOf hphase 2
  have h₃ := computableInO_parserLtConstOf hphase 3
  have htagRange := computableInO_parserLtConstOf hv 5
  have hnone := const (encIn := parserRoundEncoding) (encMid := encList parserRecordEncoding) []
  have herr := const (encIn := parserRoundEncoding) (encMid := encList parserRecordEncoding)
    [(7, 0, 0)]
  have hsingle : ComputableInDegree (fun r : ParserRecord => [r])
      parserRecordEncoding (encList parserRecordEncoding) 1 1 :=
    .of_frame fun _ => by rw [encList_cons, encList_nil, List.append_nil]
  have hgate := hsingle.inO_one.comp_linear (htag.prod (ha.prod hv))
  have hnum := h₁.iteDecide (htagRange.iteDecide hnone herr) (h₂.iteDecide hnone hgate)
  have hp := snd parserRecordEncoding evaluatorPayloadEncoding
  have hhead := h₁.and' (hp.optionGetD (0, false)).snd'
  have hstop := hl.ite (const (encMid := encList parserRecordEncoding) [(5, 0, 0)])
    (const [(6, 0, 0)])
  refine ((h₃.iteDecide (ho.ite hnum (hhead.ite hstop herr)) hnone).of_enc_eq fun p => ?_).mono
    8 (fun p => ?_) (fun p => ?_)
  · by_cases hp : p.1.1 < 1 <;> simp [parserFieldEmit, hp]
  all_goals unfold parserRoundEncoding; split_ifs <;> omega

/-- Stored fields are charged until the current gate is emitted or rejected. A tag in
phase one can be copied once more when the first argument becomes available. -/
def parserFieldPotential (s : ParserFields) : ℕ :=
  2 * (encNat s.1).length +
    (if s.1 < 2 then 6 else 2) * (encNat s.2.1).length + (encNat s.2.2).length

theorem parserFieldNext_amortized (p : ParserRound) :
    (parserRecordEncoding p.1).length + (parserRecordEncoding (parserFieldNext p)).length +
      parserFieldPotential (parserFieldNext p) ≤
    parserFieldPotential p.1 + 10 * (evaluatorPayloadEncoding p.2).length + 20 := by
  have hv := parserFieldValue_length p
  unfold parserFieldNext parserNumericNext
  split_ifs <;>
    simp only [parserFieldPotential, length_encPair, length_encNat_eq_size] at hv ⊢ <;>
    split_ifs <;> norm_num [show Nat.size 0 = 0 by decide, show Nat.size 1 = 1 by decide,
      show Nat.size 2 = 2 by decide, show Nat.size 3 = 2 by decide] <;> omega

open Finset in
theorem parserFieldStates_amortized (s : ParserFields) (ts : List (Option (ℕ × Bool))) :
    let state := streamState s parserFieldNext ts
    (∑ j ∈ range ts.length,
      ((parserRecordEncoding (state j)).length + (parserRecordEncoding (state (j + 1))).length)) ≤
    parserFieldPotential s +
      ∑ j ∈ range ts.length, (10 * (evaluatorPayloadEncoding (ts[j]?.getD none)).length + 20) := by
  dsimp only
  let state := streamState s parserFieldNext ts
  let pot := fun j => parserFieldPotential (state j)
  let width := fun j => (parserRecordEncoding (state j)).length
  let charge := fun (j : ℕ) => 10 * (evaluatorPayloadEncoding (ts[j]?.getD none)).length + 20
  change (∑ j ∈ range ts.length, (width j + width (j + 1))) ≤
    pot 0 + ∑ j ∈ range ts.length, charge j
  have hround : ∀ j < ts.length, width j + width (j + 1) + pot (j + 1) ≤
      pot j + charge j := by
    intro j hj
    have hstate : state (j + 1) = parserFieldNext (state j, ts[j]) :=
      streamState_succ s parserFieldNext ts hj
    have hr := parserFieldNext_amortized (state j, ts[j])
    change width j + (parserRecordEncoding (parserFieldNext (state j, ts[j]))).length +
      parserFieldPotential (parserFieldNext (state j, ts[j])) ≤
        pot j + 10 * (evaluatorPayloadEncoding ts[j]).length + 20 at hr
    simpa only [width, pot, charge, hstate, List.getElem?_eq_getElem hj, Option.getD_some,
      Nat.add_assoc] using hr
  have hprefix (n : ℕ) (hn : n ≤ ts.length) :
      (∑ j ∈ range n, (width j + width (j + 1))) + pot n ≤ pot 0 + ∑ j ∈ range n, charge j := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, sum_range_succ]
      have hstep := hround n (by omega)
      have hprev := ih (by omega)
      omega
  have h := hprefix ts.length le_rfl
  omega

theorem parserFieldTokenCharge_le (ts : List (Option (ℕ × Bool))) :
    (∑ j ∈ Finset.range ts.length,
      ((evaluatorPayloadEncoding (ts[j]?.getD none)).length + 1)) ≤
      (encList evaluatorPayloadEncoding ts).length := by
  induction ts with
  | nil => simp [encList_nil]
  | cons a ts ih =>
    simp only [List.length_cons, Finset.sum_range_succ', List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, encList_cons, length_frame, List.length_append]
    omega

theorem parserFieldInputWidth_le (ts : List (Option (ℕ × Bool))) :
    parserFieldInputWidth ts ≤ 3 * (parserFieldInputEncoding ts).length + 7 := by
  have h : listMax (fun t => (evaluatorPayloadEncoding t).length) ts ≤
      (encList evaluatorPayloadEncoding ts).length :=
    listMax_le fun t ht =>
      SizedListEncoding.length_elem_le (encA := evaluatorPayloadEncoding)
        (encL := encList evaluatorPayloadEncoding) _ _ ht
  unfold parserFieldInputWidth evaluatorFieldStreamWidth
  change 3 * ((parserRecordEncoding (0, 0, 0)).length + _) + 7 ≤
    3 * (encPair parserRecordEncoding (encList evaluatorPayloadEncoding) ((0, 0, 0), ts)).length + 7
  simp only [length_encPair]
  omega

def parserFieldRoundCharge (ts : List (Option (ℕ × Bool))) (j : ℕ) : ℕ :=
  let state := streamState (0, 0, 0) parserFieldNext ts
  (parserRecordEncoding (state j)).length + (parserRecordEncoding (state (j + 1))).length +
    (evaluatorPayloadEncoding (ts[j]?.getD none)).length + 1

theorem parserFieldRoundCharge_sum (ts : List (Option (ℕ × Bool))) :
    (∑ j ∈ Finset.range ts.length, parserFieldRoundCharge ts j) ≤
      21 * (parserFieldInputEncoding ts).length := by
  have hs := parserFieldStates_amortized (0, 0, 0) ts
  have ht := parserFieldTokenCharge_le ts
  have hc : (∑ j ∈ Finset.range ts.length,
      (10 * (evaluatorPayloadEncoding (ts[j]?.getD none)).length + 20)) ≤
      20 * (∑ j ∈ Finset.range ts.length,
        ((evaluatorPayloadEncoding (ts[j]?.getD none)).length + 1)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by omega
  have hi : (encList evaluatorPayloadEncoding ts).length ≤ (parserFieldInputEncoding ts).length := by
    change _ ≤ (encPair parserRecordEncoding (encList evaluatorPayloadEncoding) ((0, 0, 0), ts)).length
    rw [length_encPair]
    change _ ≤ 2 * (parserRecordEncoding (0, 0, 0)).length + 1 +
      (encList evaluatorPayloadEncoding ts).length
    omega
  have hp : parserFieldPotential (0, 0, 0) = 0 := by decide
  rw [hp] at hs
  simp only [parserFieldRoundCharge, Nat.add_assoc, Finset.sum_add_distrib] at hs ht hc ⊢
  omega

/-- Group a classified field stream in linear time with working space linear in the largest field. -/
theorem computableInTimeAndSpace_groupEvaluatorFields_linear :
    ∃ c : ℕ, ComputableInTimeAndSpace (groupEvaluatorFields (0, 0, 0))
      parserFieldInputEncoding (encList parserRecordEncoding)
      (fun ts => c * ((parserFieldInputEncoding ts).length + 1))
      (fun ts => c * (parserFieldInputWidth ts + 1)) := by
  obtain ⟨cn, hn, _⟩ := Internal.NormalForm.inO computableInO_parserFieldNext
  obtain ⟨ce, he, _⟩ := Internal.NormalForm.inO computableInO_parserFieldEmit
  obtain ⟨cf, hf, _⟩ := Internal.NormalForm.inO
    (ComputableInO.const (encIn := parserRecordEncoding) (encMid := encUnit) ())
  let C := 2 * (cn + ce) + 1
  have hstate (ts : List (Option (ℕ × Bool))) (j : ℕ) :
      (parserRecordEncoding (streamState (0, 0, 0) parserFieldNext ts j)).length ≤
        parserFieldInputWidth ts := parser_streamState_length ((0, 0, 0), ts) j
          (show (0 : ℕ) ≤ 3 by decide)
  have htoken (ts : List (Option (ℕ × Bool))) (j : ℕ) (hj : j < ts.length) :
      (evaluatorPayloadEncoding ts[j]).length ≤ parserFieldInputWidth ts := by
    have h := le_listMax (f := fun t => (evaluatorPayloadEncoding t).length) (List.getElem_mem hj)
    unfold parserFieldInputWidth evaluatorFieldStreamWidth
    simp only at h ⊢
    omega
  obtain ⟨k, h⟩ := ComputableTidilyInTimeAndSpace.streamFold_pair_sum
    (encIn := parserFieldInputEncoding) (encOut := encList parserRecordEncoding)
    Internal.NativeCompiler.frameValueReader (fun a => frame (evaluatorPayloadEncoding a))
    (fun a => frame_ne_nil (evaluatorPayloadEncoding a))
    (fun a rest => Internal.NativeCompiler.read_frameValueReader (evaluatorPayloadEncoding a) rest)
    (fun _ => (0, 0, 0)) id (fun _ => rfl) hn he hf
    (g := groupEvaluatorFields (0, 0, 0))
    (fun ts => by rw [groupEvaluatorFields_stream, encUnit_apply, List.append_nil, id_eq])
    (roundCost := fun ts j => C * parserFieldRoundCharge ts j)
    (sMax := fun ts => 3 * C * (parserFieldInputWidth ts + 1))
    (lMax := parserFieldInputWidth)
    (fun ts j hj => by
      change j < ts.length at hj
      simp only [id_eq, parserFieldRoundCharge, List.getElem?_eq_getElem hj, Option.getD_some,
        parserRoundEncoding, length_encPair]
      unfold C
      nlinarith)
    (fun ts j hj => by
      have hs := hstate ts j
      have ht := htoken ts j hj
      simp only [id_eq, parserRoundEncoding, length_encPair] at hs ⊢
      have hb := Nat.mul_le_mul_left (cn + ce) (show
        2 * (parserRecordEncoding (streamState (0, 0, 0) parserFieldNext ts j)).length + 1 +
          (evaluatorPayloadEncoding ts[j]).length + 1 ≤ 3 * (parserFieldInputWidth ts + 1) by
            simp only [length_encPair]; omega)
      simp only [length_encPair] at hb
      unfold C
      nlinarith)
    (fun ts j _ => hstate ts j) htoken
  refine ⟨k * (8 * cf + 24 * C + 10), h.computableInTimeAndSpace.mono (fun ts => ?_) (fun ts => ?_)⟩
  · simp only [id_eq, ← Finset.mul_sum]
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    have hs := parserFieldRoundCharge_sum ts
    have hw := parserFieldInputWidth_le ts
    have ht := Nat.mul_le_mul_left C hs
    have hf := Nat.mul_le_mul_left cf (show
      (parserRecordEncoding (streamState (0, 0, 0) parserFieldNext ts ts.length)).length + 1 ≤
        8 * ((parserFieldInputEncoding ts).length + 1) by
          have := hstate ts ts.length
          omega)
    nlinarith
  · simp only [id_eq, Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    have hf := Nat.mul_le_mul_left cf
      (Nat.add_le_add_right (hstate ts ts.length) 1)
    nlinarith

/-- Classify raw field payloads and emit parsed records in time linear in the framed input. -/
theorem computableInO_groupEvaluatorPayloads :
    ComputableInO (groupEvaluatorFields (0, 0, 0) ∘ List.map classifyEvaluatorPayload)
      (encList encBits) (encList parserRecordEncoding)
      (fun ts => (encList encBits ts).length) (fun ts => (encList encBits ts).length) := by
  obtain ⟨c, hg⟩ := computableInTimeAndSpace_groupEvaluatorFields_linear
  have hparse : ComputableInO (groupEvaluatorFields (0, 0, 0))
      parserFieldInputEncoding (encList parserRecordEncoding)
      (fun ts => (parserFieldInputEncoding ts).length)
      (fun ts => (parserFieldInputEncoding ts).length) := by
    apply ComputableInO.of_bounds hg (8 * c)
    · intro ts
      rw [Nat.mul_comm 8 c, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    · intro ts
      rw [Nat.mul_comm 8 c, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (by have := parserFieldInputWidth_le ts; omega)
    · intro ts
      refine (hg.length_le ts).trans ?_
      rw [Nat.mul_comm 8 c, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
  let E := encList evaluatorPayloadEncoding
  have hpack : ComputableInO (fun ts : List (Option (ℕ × Bool)) => ts) E parserFieldInputEncoding
      (fun ts => (E ts).length) (fun ts => (E ts).length) := by
    have h := (ComputableInO.const (encIn := E) (encMid := parserRecordEncoding) (0, 0, 0)).prod
      (ComputableInO.id' (encMid := E))
    have hp : ComputableInO (fun ts : List (Option (ℕ × Bool)) => ts) E parserFieldInputEncoding
        (fun ts => (E ts).length + (E ts).length) (fun ts => (E ts).length + (E ts).length) :=
      h.of_enc_eq fun _ => rfl
    exact hp.mono 2 (fun _ => by omega) (fun _ => by omega)
  exact hparse.comp_linear
    (hpack.comp_linear (computableInO_mapRecords_linear computableInO_classifyEvaluatorPayload))

end PCP.BGHSV05
