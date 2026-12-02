import PCP.BGHSV05.Machine.EccStage.AnalysisPass
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut

/-!
# Native linear-time ECC requests
-/

namespace PCP.BGHSV05

open Turing.MultiTapeTM Codes.Spielman Codes.Spielman.VariableLength

/-- Emit one mark per group of four input bits, followed by a unary delimiter. -/
def eccQuarterTagT : Transducer Bool (Fin 4) where
  q₀ := 0
  step q _ := (q + 1, if q = 3 then [true] else [])
  final _ := [false]
  length_step_le q _ := by split <;> simp
  length_final_le _ := by simp

/-- Test whether the input ends on a four-bit boundary. -/
def eccQuarterCheckT : Transducer Bool (Fin 4) where
  q₀ := 0
  step q _ := (q + 1, [])
  final q := [decide (q = 0)]
  length_step_le _ _ := by simp
  length_final_le _ := by simp

theorem eccQuarterTagT_run (q : Fin 4) (w : List Bool) :
    eccQuarterTagT.run q w = bghsv2UnaryNat ((q.val + w.length) / 4) := by
  induction w generalizing q with
  | nil =>
    have h := q.isLt
    simp [Transducer.run, eccQuarterTagT, bghsv2UnaryNat,
      show q.val / 4 = 0 by omega]
  | cons b w ih =>
    rw [Transducer.run_cons]
    change (if q = 3 then [true] else []) ++ eccQuarterTagT.run (q + 1) w = _
    rw [ih]
    by_cases h : q = 3
    · subst q
      rw [ite_eq_left rfl, List.singleton_append]
      change true :: bghsv2UnaryNat ((0 + w.length) / 4) =
        bghsv2UnaryNat ((3 + (w.length + 1)) / 4)
      rw [show (3 + (w.length + 1)) / 4 = (0 + w.length) / 4 + 1 by omega]
      simp [bghsv2UnaryNat, List.replicate_succ]
    · have hv : (q + 1).val = q.val + 1 := by
        fin_cases q <;> simp_all
      rw [ite_eq_right h, List.nil_append, hv, List.length_cons, Nat.add_right_comm, Nat.add_assoc]

theorem eccQuarterCheckT_run (q : Fin 4) (w : List Bool) :
    eccQuarterCheckT.run q w = [decide ((q.val + w.length) % 4 = 0)] := by
  induction w generalizing q with
  | nil =>
    have h : q.val % 4 = q.val := Nat.mod_eq_of_lt q.isLt
    simp only [Transducer.run, eccQuarterCheckT, List.length_nil, Nat.add_zero, h]
    fin_cases q <;> rfl
  | cons b w ih =>
    rw [Transducer.run_cons]
    change eccQuarterCheckT.run (q + 1) w = _
    rw [ih]
    have hv : (q + 1).val = (q.val + 1) % 4 := by fin_cases q <;> rfl
    rw [hv, Nat.mod_add_mod, List.length_cons, Nat.add_right_comm, Nat.add_assoc]

theorem computableInO_eccQuarterWord :
    ComputableInO eccQuarterWord encBits encBits List.length List.length := by
  have htag : ComputableInO (fun w : List Bool => bghsv2UnaryNat (w.length / 4))
      encBits encBits List.length List.length :=
    (ComputableInDegree.of_transducer eccQuarterTagT fun w => by
      simpa [encBits_apply, Fin.val_zero, eccQuarterTagT] using
        (eccQuarterTagT_run 0 w).symm).inO_one
  have hcheck : ComputableInO (fun w : List Bool => decide (w.length = 4 * (w.length / 4)))
      encBits encBool List.length List.length := by
    refine (ComputableInDegree.of_transducer eccQuarterCheckT fun w => ?_).inO_one
    rw [eccQuarterCheckT_run]
    change [decide (w.length = 4 * (w.length / 4))] =
      [decide ((0 + w.length) % 4 = 0)]
    have he : w.length = 4 * (w.length / 4) ↔ (0 + w.length) % 4 = 0 := by omega
    simp [he]
  have hcopy : ComputableInO (fun w : List Bool => w) encBits encBits
      List.length List.length := ComputableInO.id'
  have h := hcheck.iteDecide (htag.bitsAppend' hcopy) (ComputableInO.const [])
  change ComputableInO (fun w : List Bool => if w.length = 4 * (w.length / 4) then
    bghsv2UnaryNat (w.length / 4) ++ w else []) _ _ _ _
  refine h.mono 3 (fun w => ?_) (fun w => ?_) <;>
    simp only [encBits_apply] <;> split <;> omega

/-- Read one selected field of a unary tag, or test for its delimiter. -/
inductive EccUnaryField where
  | count | tail | valid

def eccUnaryFieldT (field : EccUnaryField) : Transducer Bool Bool where
  q₀ := false
  step passed b :=
    match field with
    | .count => (passed || !b, if !passed && b then [true] else [])
    | .tail => (passed || !b, if passed then [b] else [])
    | .valid => (passed || !b, [])
  final passed := match field with
    | .valid => [passed]
    | _ => []
  length_step_le passed b := by cases field <;> cases passed <;> cases b <;> decide
  length_final_le passed := by cases field <;> cases passed <;> decide

theorem eccUnaryFieldT_run_passed (w : List Bool) :
    (eccUnaryFieldT .count).run true w = [] ∧
      (eccUnaryFieldT .tail).run true w = w ∧
      (eccUnaryFieldT .valid).run true w = [true] := by
  induction w with
  | nil => decide
  | cons b w ih =>
    cases b <;> simpa [Transducer.run_cons, eccUnaryFieldT] using ih

theorem eccUnaryFieldT_run (w : List Bool) :
    (eccUnaryFieldT .count).run false w = encUnary (w.takeWhile id).length ∧
      (eccUnaryFieldT .tail).run false w = (w.dropWhile id).drop 1 ∧
      (eccUnaryFieldT .valid).run false w = [!(w.dropWhile id).isEmpty] := by
  induction w with
  | nil => decide
  | cons b w ih =>
    cases b
    · simpa [Transducer.run_cons, eccUnaryFieldT, encUnary_apply] using
        eccUnaryFieldT_run_passed w
    · simpa [Transducer.run_cons, eccUnaryFieldT, encUnary_apply, List.replicate_succ] using ih

theorem bghsv2DecodeUnary_eq_listFields (w : List Bool) :
    bghsv2DecodeUnary w =
      if !(w.dropWhile id).isEmpty then
        some ((w.takeWhile id).length, (w.dropWhile id).drop 1)
      else none := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b
    · rfl
    · simp only [bghsv2DecodeUnary, ih, List.takeWhile_cons, List.dropWhile_cons,
        id, ite_true, List.length_cons]
      split_ifs <;> rfl

theorem computableInO_bghsv2DecodeUnary :
    ComputableInO bghsv2DecodeUnary encBits (encOption (encPair encUnary encBits))
      List.length List.length := by
  have hc : ComputableInO (fun w : List Bool => (w.takeWhile id).length)
      encBits encUnary List.length List.length :=
    (ComputableInDegree.of_transducer (eccUnaryFieldT .count) fun w =>
      (eccUnaryFieldT_run w).1.symm).inO_one
  have ht : ComputableInO (fun w : List Bool => (w.dropWhile id).drop 1)
      encBits encBits List.length List.length :=
    (ComputableInDegree.of_transducer (eccUnaryFieldT .tail) fun w =>
      (eccUnaryFieldT_run w).2.1.symm).inO_one
  have hv : ComputableInO (fun w : List Bool => !(w.dropWhile id).isEmpty)
      encBits encBool List.length List.length :=
    (ComputableInDegree.of_transducer (eccUnaryFieldT .valid) fun w =>
      (eccUnaryFieldT_run w).2.2.symm).inO_one
  have h := hv.ite (ComputableInO.some'.comp_linear (hc.prod ht)) (ComputableInO.const none)
  refine (h.of_enc_eq fun w => congrArg _ (bghsv2DecodeUnary_eq_listFields w)).mono 3
    (fun w => ?_) (fun w => ?_) <;>
      simp only [encBits_apply] <;> split <;> omega

/-- The odd-indexed bits of a word, starting with index one. -/
def eccOddBits : List Bool → List Bool
  | _ :: b :: rest => b :: eccOddBits rest
  | _ => []

def eccOddBitsT : Transducer Bool Bool where
  q₀ := false
  step odd b := (!odd, if odd then [b] else [])
  final _ := []
  length_step_le odd b := by cases odd <;> simp
  length_final_le _ := by simp

theorem eccOddBitsT_run : ∀ w, eccOddBitsT.run false w = eccOddBits w
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    rw [Transducer.run_cons]
    change eccOddBitsT.run true (b :: rest) = _
    rw [Transducer.run_cons]
    change b :: eccOddBitsT.run false rest = b :: eccOddBits rest
    rw [eccOddBitsT_run rest]

theorem getElem?_eccOddBits : ∀ (w : List Bool) (i : ℕ),
    (eccOddBits w)[i]? = w[2 * i + 1]?
  | [], _ => rfl
  | [_], i => by
    change none = [_][2 * i + 1]?
    rw [List.getElem?_eq_none (by simp)]
  | _ :: b :: rest, 0 => rfl
  | _ :: b :: rest, i + 1 => by
    simp only [eccOddBits, List.getElem?_cons_succ, getElem?_eccOddBits rest,
      show 2 * (i + 1) + 1 = (2 * i + 1) + 1 + 1 by omega]

theorem computableInO_eccOddBits :
    ComputableInO eccOddBits encBits encBits List.length List.length :=
  (ComputableInDegree.of_transducer eccOddBitsT fun w => (eccOddBitsT_run w).symm).inO_one

/-- The first `t` odd-indexed bits are exactly the data track of the first half. -/
theorem eccOddBits_take_eq {t : ℕ} (w : Fin (4 * t) → Bool) :
    (eccOddBits (List.ofFn w)).take t =
      List.ofFn (fun i : Fin t => !eccStarDelimiterTrack (bghsv2FirstHalf t w) i) := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_take, getElem?_eccOddBits]
  by_cases hi : i < t
  · have hj : 2 * i + 1 < 4 * t := by omega
    simp [hi, hj, eccStarDelimiterTrack, bghsv2FirstHalf]
  · simp [hi]

theorem bghsv2DecodeUnary_replicate_true (t : ℕ) :
    bghsv2DecodeUnary (List.replicate t true) = none := by
  induction t with
  | zero => rfl
  | succ t ih => simp [List.replicate_succ, bghsv2DecodeUnary, ih]

theorem eccDecode_dataTrack {t : ℕ} (w : Fin (2 * t) → Bool) :
    bghsv2DecodeUnary (List.ofFn fun i : Fin t => !eccStarDelimiterTrack w i) =
      (eccStarScaleRecognizer w).map fun m =>
        (m.val, (List.ofFn fun i : Fin t => !eccStarDelimiterTrack w i).drop (m.val + 1)) := by
  let track := List.ofFn fun i : Fin t => !eccStarDelimiterTrack w i
  change bghsv2DecodeUnary track =
    (eccStarScaleRecognizer w).map fun m => (m.val, track.drop (m.val + 1))
  cases hrec : eccStarScaleRecognizer w with
  | none =>
    have hnone := Fin.find?_eq_none_iff.mp hrec
    have htrack : track = List.replicate t true := by
      apply List.ext_getElem?
      intro i
      by_cases hi : i < t
      · simp [track, hi, hnone]
      · simp [track, hi]
    rw [htrack]
    exact bghsv2DecodeUnary_replicate_true t
  | some m =>
    obtain ⟨hm, hpre⟩ := (eccStarScaleRecognizer_eq_some_iff w m).mp hrec
    have htake : track.take m.val = List.replicate m.val true := by
      apply List.ext_getElem?
      intro i
      rw [List.getElem?_take, List.getElem?_replicate]
      by_cases hi : i < m.val
      · have ht : i < t := hi.trans m.isLt
        have hbit := hpre ⟨i, ht⟩ hi
        simp [track, hi, ht, hbit]
      · simp [hi]
    have hdrop : track.drop m.val = false :: track.drop (m.val + 1) := by
      have hlt : m.val < track.length := by simp [track]
      rw [List.drop_eq_getElem_cons hlt]
      simp [track, hm]
    have hsplit : track = bghsv2UnaryNat m.val ++ track.drop (m.val + 1) := by
      calc
        track = track.take m.val ++ track.drop m.val := (List.take_append_drop _ _).symm
        _ = _ := by rw [htake, hdrop]; simp [bghsv2UnaryNat]
    exact bghsv2DecodeUnary_eq_some_iff.mpr hsplit

theorem eccTake_dataTrack {t : ℕ} (w : Fin (2 * t) → Bool) {m : ℕ}
    (hmt : m + 1 + m ≤ t) :
    ((List.ofFn fun i : Fin t => !eccStarDelimiterTrack w i).drop (m + 1)).take m =
      List.ofFn (eccStarMessage hmt w) := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_take, List.getElem?_drop]
  by_cases hi : i < m
  · have ht : m + 1 + i < t := by omega
    simp [hi, ht, eccStarDelimiterTrack, eccStarMessage]
  · simp [hi]

/-- Build the ECC request from the quarter tag and the odd-indexed data track. -/
def eccRequestFromQuarter (v : List Bool) : List Bool :=
  match bghsv2DecodeUnary v with
  | none => []
  | some (t, w) =>
    match bghsv2DecodeUnary ((eccOddBits w).take t) with
    | none => []
    | some (m, rest) =>
      if m + 1 + m ≤ t then bghsv2UnaryNat t ++ rest.take m else []

theorem eccRequestFromQuarter_unary {t : ℕ} (w : Fin (4 * t) → Bool) :
    eccRequestFromQuarter (bghsv2UnaryNat t ++ List.ofFn w) = bghsv2EccRequestAt t w := by
  rw [eccRequestFromQuarter, bghsv2DecodeUnary_unaryNat]
  simp only
  rw [eccOddBits_take_eq, eccDecode_dataTrack, bghsv2EccRequestAt, eccStarParse]
  cases hrec : eccStarScaleRecognizer (bghsv2FirstHalf t w) with
  | none => rfl
  | some m =>
    by_cases hm : m.val + 1 + m.val ≤ t
    · simp [hm, eccTake_dataTrack _ hm]
    · simp [hm]

theorem bghsv2EccRequestWord_eq_quarter (w : List Bool) :
    bghsv2EccRequestWord w = eccRequestFromQuarter (eccQuarterWord w) := by
  unfold bghsv2EccRequestWord eccQuarterWord
  split
  · next h =>
    let x : Fin (4 * (w.length / 4)) → Bool := fun i => w.getD i.val false
    have he : List.ofFn x = w := ofFn_getD_of_length h
    exact (eccRequestFromQuarter_unary x).symm.trans
      (congrArg (fun y => eccRequestFromQuarter (bghsv2UnaryNat (w.length / 4) ++ y)) he)
  · rfl

/-- A unary comparison uses a linear cut of the first word by the second count. -/
theorem computableInO_eccUnaryLe :
    ComputableInO (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) (encPair encUnary encUnary) encBool
      (fun p => (encPair encUnary encUnary p).length)
      (fun p => (encPair encUnary encUnary p).length) := by
  let ie := encPair encUnary encUnary
  have hpair : ComputableInO (fun p : ℕ × ℕ => (encUnary p.1, p.2)) ie
      (encPair encBits encUnary) (fun p => (ie p).length) (fun p => (ie p).length) :=
    .of_eq fun _ => rfl
  have hcut := ComputableInDegree.bitsDrop.inO_one.comp_linear hpair
  have hlist := ComputableInDegree.bitsToList.inO_one.comp_linear hcut
  have htest := (ComputableInDegree.listIsEmpty encBool).inO_one.comp_linear hlist
  refine htest.of_enc_eq fun p => congrArg encBool ?_
  simp [Function.comp_apply, encUnary_apply]
  omega

theorem computableInO_eccUnaryTag :
    ComputableInO bghsv2UnaryNat encUnary encBits
      (fun n => (encUnary n).length) (fun n => (encUnary n).length) := by
  have hraw : ComputableInO (fun n => encUnary n) encUnary encBits
      (fun n => (encUnary n).length) (fun n => (encUnary n).length) :=
    .of_eq fun _ => rfl
  exact ((hraw.bitsAppend' (ComputableInO.const [false])).of_enc_eq fun _ => rfl).mono 2
    (fun _ => by omega) (fun _ => by omega)

/-- Read (t), then parse the first (t) odd-indexed bits of the payload. -/
def eccRequestFields (v : List Bool) : ℕ × Option (ℕ × List Bool) :=
  let p := (bghsv2DecodeUnary v).getD (0, [])
  (p.1, bghsv2DecodeUnary ((eccOddBits p.2).take p.1))

abbrev eccRequestFieldsEncoding := encPair encUnary (encOption (encPair encUnary encBits))

theorem computableInO_eccRequestFields :
    ComputableInO eccRequestFields encBits eccRequestFieldsEncoding List.length List.length := by
  have hp := computableInO_bghsv2DecodeUnary.optionGetD (0, [])
  have ht := hp.fst'
  have hodd := computableInO_eccOddBits.comp_linear hp.snd'
  have hcut := ComputableInDegree.bitsTake.inO_one.comp_linear (hodd.prod ht)
  have hdecode := computableInO_bghsv2DecodeUnary.comp_linear hcut
  exact ((ht.prod hdecode).of_enc_eq fun _ => rfl).mono 3
    (fun _ => by omega) (fun _ => by omega)

/-- Form the two lengths used to check whether the message fits. -/
def eccRequestFitInput (p : ℕ × Option (ℕ × List Bool)) : ℕ × ℕ :=
  let m := (p.2.getD (0, [])).1
  (m + 1 + m, p.1)

theorem computableInO_eccRequestFitInput :
    ComputableInO eccRequestFitInput eccRequestFieldsEncoding (encPair encUnary encUnary)
      (fun p => (eccRequestFieldsEncoding p).length)
      (fun p => (eccRequestFieldsEncoding p).length) := by
  have ht := ComputableInO.fst encUnary (encOption (encPair encUnary encBits))
  have ho := ComputableInO.snd encUnary (encOption (encPair encUnary encBits))
  have hm := (ho.optionGetD (0, [])).fst'
  have hs := ComputableInO.unarySucc'.comp_linear hm
  have hadd := hs.append hm
    (encOut := encUnary) (g := fun p => (p.2.getD (0, [])).1 + 1 + (p.2.getD (0, [])).1)
    (fun p => by simp [Function.comp_apply, encUnary_apply, List.replicate_add])
  exact ((hadd.prod ht).of_enc_eq fun _ => rfl).mono 3
    (fun _ => by unfold eccRequestFieldsEncoding; omega)
    (fun _ => by unfold eccRequestFieldsEncoding; omega)

/-- Emit a request if the decoded message fits within the allotted odd-indexed data track. -/
def eccRequestEmit (p : ℕ × Option (ℕ × List Bool)) : List Bool :=
  match p.2 with
  | none => []
  | some (m, rest) =>
    if m + 1 + m ≤ p.1 then bghsv2UnaryNat p.1 ++ rest.take m else []

theorem computableInO_eccRequestEmit :
    ComputableInO eccRequestEmit eccRequestFieldsEncoding encBits
      (fun p => (eccRequestFieldsEncoding p).length)
      (fun p => (eccRequestFieldsEncoding p).length) := by
  have ht := ComputableInO.fst encUnary (encOption (encPair encUnary encBits))
  have ho := ComputableInO.snd encUnary (encOption (encPair encUnary encBits))
  have hp := ho.optionGetD (0, [])
  have hfit := computableInO_eccUnaryLe.comp_linear computableInO_eccRequestFitInput
  have hmsg := ComputableInDegree.bitsTake.inO_one.comp_linear (hp.snd'.prod hp.fst')
  have htag := computableInO_eccUnaryTag.comp_linear ht
  have hgood := ho.optionIsSome.and' hfit
  have hout := hgood.ite (htag.bitsAppend' hmsg) (ComputableInO.const [])
  refine (hout.of_enc_eq fun ⟨t, o⟩ => ?_).mono 5 (fun p => ?_) (fun p => ?_)
  · cases o with
    | none => rfl
    | some payload =>
      obtain ⟨m, rest⟩ := payload
      by_cases h : m + 1 + m ≤ t <;>
        simp [eccRequestEmit, eccRequestFitInput, Function.comp_apply, h]
  all_goals unfold eccRequestFieldsEncoding; split <;> omega

/-- The encoder request uses only linear time and output space on CSLib Frontier. -/
theorem computableInO_bghsv2EccRequestWord :
    ComputableInO bghsv2EccRequestWord encBits encBits List.length List.length := by
  have hmain := computableInO_eccRequestEmit.comp_linear computableInO_eccRequestFields
  refine (hmain.comp_linear computableInO_eccQuarterWord).of_enc_eq fun w => congrArg encBits ?_
  rw [bghsv2EccRequestWord_eq_quarter]
  change eccRequestFromQuarter (eccQuarterWord w) = eccRequestEmit (eccRequestFields (eccQuarterWord w))
  generalize eccQuarterWord w = v
  cases h : bghsv2DecodeUnary v with
  | none => simp [eccRequestFromQuarter, eccRequestFields, eccRequestEmit, h, bghsv2DecodeUnary]
  | some p => cases p; simp [eccRequestFromQuarter, eccRequestFields, eccRequestEmit, h]

end PCP.BGHSV05
