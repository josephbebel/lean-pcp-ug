import PCP.BGHSV05.Machine.LayeredEval.Merged
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamFold

/-! Native record emission for the merged layered evaluator. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM

theorem binBE_eq_reverse_lowBits (w n : ℕ) : binBE w n = (Cslib.BitString.lowBits w n).reverse := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih =>
    rw [binBE, ih]
    simp only [Cslib.BitString.lowBits, List.range_succ_eq_map, List.map_cons, List.reverse_cons,
      List.map_map, Nat.testBit_zero]
    congr 2
    apply List.map_congr_left
    intro i _
    exact Nat.testBit_div_two n i

theorem lowBits_eq_take_padded (w n : ℕ) :
    Cslib.BitString.lowBits w n = (n.bits ++ List.replicate w false).take w := by
  apply List.ext_getElem
  · simp [Cslib.BitString.lowBits, List.length_take]
  · intro i hi _
    have hw : i < w := by simpa [Cslib.BitString.lowBits] using hi
    rw [List.getElem_take]
    simp only [Cslib.BitString.lowBits, List.getElem_map, List.getElem_range]
    by_cases hn : i < n.bits.length
    · rw [List.getElem_append_left hn, Nat.testBit_eq_inth, List.getI_eq_getElem]
    · rw [List.getElem_append_right (by omega), List.getElem_replicate]
      apply Nat.testBit_eq_false_of_lt
      exact Nat.size_le.mp (by rw [← Nat.size_eq_bits_len]; omega)

theorem computableInPolyTime_binBE {α : Type} {enc : α ↪ List Bool} {w n : α → ℕ}
    (hw : ComputableInPolyTime w enc encUnary) (hn : ComputableInPolyTime n enc encNat) :
    ComputableInPolyTime (fun p => binBE (w p) (n p)) enc encBits := by
  open ComputableInPolyTime in
  have hb := (of_eq (f := Nat.bits) (encIn := encNat) (encOut := encBits) fun _ => rfl).comp hn
  have hp := bitsAppend hb ((bitsReplicate false).comp hw)
  have ht := ComputableInDegree.bitsTake.computableInPolyTime.comp (hp.prod hw)
  exact (bitsReverse.comp ht).of_enc_eq fun p => by
    rw [encBits_apply, binBE_eq_reverse_lowBits, lowBits_eq_take_padded]
    rfl

theorem computableInPolyTime_mkRec3 {α : Type} {enc : α ↪ List Bool}
    {w a b c : α → ℕ} {value : α → Bool}
    (hw : ComputableInPolyTime w enc encUnary) (ha : ComputableInPolyTime a enc encNat)
    (hb : ComputableInPolyTime b enc encNat) (hc : ComputableInPolyTime c enc encNat)
    (hv : ComputableInPolyTime value enc encBool) :
    ComputableInPolyTime (fun p => mkRec3 (w p) (a p) (b p) (c p) (value p)) enc encBits := by
  open ComputableInPolyTime in
  have hbit : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits :=
    of_eq fun _ => rfl
  have h := bitsAppend (bitsAppend (bitsAppend (computableInPolyTime_binBE hw ha)
    (computableInPolyTime_binBE hw hb)) (computableInPolyTime_binBE hw hc)) (hbit.comp hv)
  exact h.of_enc_eq fun p => by simp [mkRec3, Function.comp_apply, List.append_assoc]

abbrev EmitValueState := ℕ × ℕ

abbrev emitValueStateEncoding : EmitValueState ↪ List Bool := encPair encUnary encNat

def emitValueNext (p : EmitValueState × Bool) : EmitValueState := (p.1.1, p.1.2 + 1)

def emitValueRecord (p : EmitValueState × Bool) : List Bool :=
  mkRec3 p.1.1 p.1.2 0 valueCode p.2

theorem computableInPolyTime_emitValueNext :
    ComputableInPolyTime emitValueNext (encPair emitValueStateEncoding encBool)
      emitValueStateEncoding := by
  open ComputableInPolyTime in
  let hs := ComputableInPolyTime.fst emitValueStateEncoding encBool
  exact (hs.fst'.prod (ComputableInPolyTime.binary_add' hs.snd'
    (ComputableInPolyTime.const 1))).of_enc_eq fun _ => rfl

theorem computableInPolyTime_emitValueRecord :
    ComputableInPolyTime emitValueRecord (encPair emitValueStateEncoding encBool) encBits := by
  open ComputableInPolyTime in
  let hs := ComputableInPolyTime.fst emitValueStateEncoding encBool
  exact (computableInPolyTime_mkRec3 hs.fst' hs.snd' (.const 0) (.const valueCode)
    (ComputableInPolyTime.snd emitValueStateEncoding encBool)).of_enc_eq fun _ => rfl

def emitValuesFrom (w i : ℕ) : List Bool → List (List Bool)
  | [] => []
  | b :: bs => mkRec3 w i 0 valueCode b :: emitValuesFrom w (i + 1) bs

theorem emitValuesFrom_stream (w i : ℕ) (bits : List Bool) :
    encList encBits (emitValuesFrom w i bits) =
      streamEmit emitValueNext (fun p => encList encBits [emitValueRecord p]) (w, i) bits := by
  induction bits generalizing i with
  | nil => rfl
  | cons b bs ih =>
    simp only [emitValuesFrom, encList_cons, streamEmit, emitValueNext, emitValueRecord,
      encList_nil, List.append_nil, ih]

theorem emitValue_streamState (w i j : ℕ) (bits : List Bool) (hj : j ≤ bits.length) :
    streamState (w, i) emitValueNext bits j = (w, i + j) := by
  unfold streamState
  have hfold (bs : List Bool) (start : ℕ) :
      bs.foldl (fun p b => emitValueNext (p, b)) (w, start) = (w, start + bs.length) := by
    induction bs generalizing start with
    | nil => rfl
    | cons b bs ih =>
      rw [List.foldl_cons, emitValueNext, ih]
      simp [Nat.add_right_comm, Nat.add_assoc]
  rw [hfold, List.length_take, Nat.min_eq_left hj]

theorem emitValuesFrom_eq_range (w i : ℕ) (bits : List Bool) :
    emitValuesFrom w i bits =
      (List.range bits.length).map fun j => mkRec3 w (i + j) 0 valueCode (bits.getD j false) := by
  induction bits generalizing i with
  | nil => rfl
  | cons b bs ih =>
    simp only [emitValuesFrom, List.length_cons, List.range_succ_eq_map, List.map_cons,
      List.map_map, List.getD_cons_zero, Nat.add_zero, ih]
    congr 1
    apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply, Nat.succ_eq_add_one, List.getD_cons_succ]
    rw [Nat.add_right_comm, Nat.add_assoc]

theorem emitValuesFrom_sentinel (w : ℕ) (bits : List Bool) :
    emitValuesFrom w 0 (bits ++ [false]) =
      (List.range (bits.length + 1)).map (valueRec w bits) := by
  rw [emitValuesFrom_eq_range]
  simp only [List.length_append, List.length_singleton, Nat.zero_add]
  apply List.map_congr_left
  intro i hi
  have hir := List.mem_range.mp hi
  by_cases hb : i < bits.length
  · simp only [valueRec, List.getD_eq_getElem?_getD, List.getElem?_append_left hb]
  · have he : i = bits.length := by omega
    subst i
    simp [valueRec, List.getD_eq_getElem?_getD]

theorem emitValuesFrom_length (w i : ℕ) (bits : List Bool) :
    (emitValuesFrom w i bits).length = bits.length := by
  rw [emitValuesFrom_eq_range, List.length_map, List.length_range]

theorem emitValuesFrom_width (w i : ℕ) (bits : List Bool) :
    ∀ r ∈ emitValuesFrom w i bits, r.length = 3 * w + 1 := by
  rw [emitValuesFrom_eq_range]
  intro r hr
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hr
  exact length_mkRec3 _ _ _ _ _

abbrev emitValueStreamEncoding : (EmitValueState × List Bool) ↪ List Bool :=
  encPair emitValueStateEncoding (encList encBool)

def emitValueStreamWidth (p : EmitValueState × List Bool) : ℕ :=
  (emitValueStateEncoding (p.1.1, p.1.2 + p.2.length)).length + 1

def emitValueStreamBudget (d : ℕ) (p : EmitValueState × List Bool) : ℕ :=
  (emitValueStreamEncoding p).length + (p.2.length + 1) * (emitValueStreamWidth p + 1) ^ d

/-- The value-vector pass streams one fixed-width record per input bit. -/
theorem computableInO_emitValuesFrom :
    ∃ d : ℕ, ComputableInO (fun p : EmitValueState × List Bool => emitValuesFrom p.1.1 p.1.2 p.2)
      emitValueStreamEncoding (encList encBits)
      (emitValueStreamBudget d) (emitValueStreamBudget d) := by
  have he := computableInPolyTime_emitValueRecord.cons' (ComputableInPolyTime.const [])
  obtain ⟨c, e, h⟩ := ComputableInTimeAndSpace.streamFold_pair_list
    (encIn := emitValueStreamEncoding) Prod.fst Prod.snd (fun _ => rfl)
    computableInPolyTime_emitValueNext he
    (g := fun p => emitValuesFrom p.1.1 p.1.2 p.2)
    (fun p => emitValuesFrom_stream p.1.1 p.1.2 p.2)
    (lMax := emitValueStreamWidth)
    (fun ⟨⟨w, i⟩, bits⟩ j hj => by
      rw [emitValue_streamState w i j bits hj]
      have hh := length_encNat_mono (Nat.add_le_add_left hj i)
      change (encNat (i + j)).length ≤ (encNat (i + bits.length)).length at hh
      simp only [emitValueStreamWidth, emitValueStateEncoding, length_encPair]
      change 2 * (encUnary w).length + 1 + (encNat (i + j)).length ≤
        2 * (encUnary w).length + 1 + (encNat (i + bits.length)).length + 1
      omega)
    (fun p j hj => by simp [emitValueStreamWidth, encBool_apply])
  let d := e + 1
  let P := fun p : EmitValueState × List Bool => (emitValueStreamWidth p + 1) ^ d
  let T := emitValueStreamBudget d
  have hT_eq (p : EmitValueState × List Bool) :
      T p = (emitValueStreamEncoding p).length + (p.2.length + 1) * P p := rfl
  have hP (p : EmitValueState × List Bool) : emitValueStreamWidth p + 1 ≤ P p :=
    Nat.le_self_pow (by dsimp [d]; omega) _
  have hE (p : EmitValueState × List Bool) : (emitValueStreamWidth p + 1) ^ e ≤ P p :=
    Nat.pow_le_pow_right (by omega) (by dsimp [d]; omega)
  have hPW (p : EmitValueState × List Bool) : P p ≤ (p.2.length + 1) * P p :=
    Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨d, ComputableInO.of_bounds h (c + 9) (T := T) (S := T) ?_ ?_ ?_⟩
  · intro p
    have hm := Nat.mul_le_mul_left (p.2.length + 1) (hE p)
    exact Nat.mul_le_mul (by omega) (by rw [hT_eq]; omega)
  · intro p
    have hm := (hE p).trans (hPW p)
    exact Nat.mul_le_mul (by omega) (by rw [hT_eq]; omega)
  · intro p
    have hsize : p.1.1 ≤ emitValueStreamWidth p := by
      simp [emitValueStreamWidth, emitValueStateEncoding, encUnary_apply]
      omega
    have hwidth := hP p
    have he := length_encList_le encBits (emitValuesFrom p.1.1 p.1.2 p.2)
      (fun r hr => by rw [encBits_apply, emitValuesFrom_width _ _ _ r hr])
    rw [emitValuesFrom_length] at he
    have hm := Nat.mul_le_mul_left p.2.length
      (show 2 * (3 * p.1.1 + 1) + 1 ≤ 9 * P p by omega)
    rw [Nat.mul_left_comm p.2.length 9] at hm
    have hT : p.2.length * P p ≤ T p + 1 := by
      have hle := Nat.mul_le_mul_right (P p) (show p.2.length ≤ p.2.length + 1 by omega)
      rw [hT_eq]
      omega
    exact he.trans (hm.trans (Nat.mul_le_mul (by omega) hT))

/-- The two source addresses and application opcode of a gate. -/
abbrev EmitGateData := ℕ × ℕ × ℕ

abbrev emitGateDataEncoding : EmitGateData ↪ List Bool :=
  encPair encNat (encPair encNat encNat)

def emitGateData (g : LayerGate) : EmitGateData := (g.args.1, g.args.2, gateCode g)

abbrev EmitRequestState := ℕ × ℕ × ℕ

abbrev emitRequestStateEncoding : EmitRequestState ↪ List Bool :=
  encPair encUnary (encPair encNat encNat)

def emitRequestNext (p : EmitRequestState × EmitGateData) : EmitRequestState :=
  (p.1.1, p.1.2.1 + 1, p.1.2.2)

def emitRequestPair (p : EmitRequestState × EmitGateData) : List (List Bool) :=
  let (w, i, m) := p.1
  let (a, b, cd) := p.2
  [mkRec3 w (min a m) (2 * i + 1) cd false,
    mkRec3 w (min b m) (2 * i + 2) cd false]

theorem computableInPolyTime_emitRequestNext :
    ComputableInPolyTime emitRequestNext (encPair emitRequestStateEncoding emitGateDataEncoding)
      emitRequestStateEncoding := by
  open ComputableInPolyTime in
  let hs := ComputableInPolyTime.fst emitRequestStateEncoding emitGateDataEncoding
  exact (hs.fst'.prod ((ComputableInPolyTime.binary_add' hs.snd'.fst'
    (ComputableInPolyTime.const 1)).prod hs.snd'.snd')).of_enc_eq fun _ => rfl

theorem computableInPolyTime_emitRequestPair :
    ComputableInPolyTime emitRequestPair (encPair emitRequestStateEncoding emitGateDataEncoding)
      (encList encBits) := by
  open ComputableInPolyTime in
  let I := encPair emitRequestStateEncoding emitGateDataEncoding
  have hs := fst emitRequestStateEncoding emitGateDataEncoding
  have hg := snd emitRequestStateEncoding emitGateDataEncoding
  have hw := hs.fst'
  have hi := hs.snd'.fst'
  have hm := hs.snd'.snd'
  have ha := hg.fst'
  have hb := hg.snd'.fst'
  have hc := hg.snd'.snd'
  have hmin {f : EmitRequestState × EmitGateData → ℕ}
      (hf : ComputableInPolyTime f I encNat) :
      ComputableInPolyTime (fun p => min (f p) p.1.2.2) I encNat :=
    ((binary_lt' hf hm).ite hf hm).of_enc_eq fun p => congrArg encNat (by
      by_cases h : f p < p.1.2.2
      · simp [h, Nat.min_eq_left h.le]
      · simp [h, Nat.min_eq_right (by omega : p.1.2.2 ≤ f p)])
  have hdouble := binary_add' hi hi
  have hslot₀ := binary_add' hdouble (const 1)
  have hslot₁ := binary_add' hdouble (const 2)
  have hfirst := computableInPolyTime_mkRec3 hw (hmin ha) hslot₀ hc (.const false)
  have hsecond := computableInPolyTime_mkRec3 hw (hmin hb) hslot₁ hc (.const false)
  refine (hfirst.cons' (hsecond.cons' (const []))).of_enc_eq fun ⟨⟨w, i, m⟩, a, b, cd⟩ => ?_
  simp [emitRequestPair, Nat.two_mul]

def emitRequestsFrom (w m i : ℕ) : List EmitGateData → List (List Bool)
  | [] => []
  | g :: gs => emitRequestPair ((w, i, m), g) ++ emitRequestsFrom w m (i + 1) gs

theorem emitRequestsFrom_coded (w m i : ℕ) (gs : List LayerGate) :
    emitRequestsFrom w m i (gs.map emitGateData) = (layerCodedFrom i gs).map (requestRec w m) := by
  induction gs generalizing i with
  | nil => rfl
  | cons g gs ih =>
    simp [emitRequestsFrom, emitRequestPair, emitGateData, requestRec, ih]

theorem emitMerged_eq_streams (w : ℕ) (v : List Bool) (gs : List LayerGate) :
    emitMerged w v gs =
      emitValuesFrom w 0 (v ++ [false]) ++ emitRequestsFrom w v.length 0 (gs.map emitGateData) := by
  rw [emitValuesFrom_sentinel, emitRequestsFrom_coded]
  rfl

theorem emitRequestsFrom_stream (w m i : ℕ) (gs : List EmitGateData) :
    encList encBits (emitRequestsFrom w m i gs) =
      streamEmit emitRequestNext (fun p => encList encBits (emitRequestPair p)) (w, i, m) gs := by
  induction gs generalizing i with
  | nil => rfl
  | cons g gs ih =>
    rw [emitRequestsFrom, encList_append, streamEmit, emitRequestNext, ← ih]

theorem emitRequest_streamState (w i m j : ℕ) (gs : List EmitGateData) (hj : j ≤ gs.length) :
    streamState (w, i, m) emitRequestNext gs j = (w, i + j, m) := by
  unfold streamState
  have hfold (xs : List EmitGateData) (start : ℕ) :
      xs.foldl (fun p g => emitRequestNext (p, g)) (w, start, m) =
        (w, start + xs.length, m) := by
    induction xs generalizing start with
    | nil => rfl
    | cons g gs ih =>
      rw [List.foldl_cons, emitRequestNext, ih]
      simp [Nat.add_right_comm, Nat.add_assoc]
  rw [hfold, List.length_take, Nat.min_eq_left hj]

theorem emitRequestsFrom_length (w m i : ℕ) (gs : List EmitGateData) :
    (emitRequestsFrom w m i gs).length = 2 * gs.length := by
  induction gs generalizing i with
  | nil => rfl
  | cons g gs ih =>
    simp [emitRequestsFrom, emitRequestPair, ih]
    omega

theorem emitRequestsFrom_width (w m i : ℕ) (gs : List EmitGateData) :
    ∀ r ∈ emitRequestsFrom w m i gs, r.length = 3 * w + 1 := by
  induction gs generalizing i with
  | nil => simp [emitRequestsFrom]
  | cons g gs ih =>
    intro r hr
    rcases List.mem_append.mp hr with h | h
    · simp only [emitRequestPair, List.mem_cons, List.mem_nil_iff, or_false] at h
      rcases h with rfl | rfl <;> apply length_mkRec3
    · exact ih _ r h

abbrev emitRequestStreamEncoding : (EmitRequestState × List EmitGateData) ↪ List Bool :=
  encPair emitRequestStateEncoding (encList emitGateDataEncoding)

def emitRequestStreamWidth (p : EmitRequestState × List EmitGateData) : ℕ :=
  (emitRequestStateEncoding (p.1.1, p.1.2.1 + p.2.length, p.1.2.2)).length +
    listMax (fun g => (emitGateDataEncoding g).length) p.2

def emitRequestStreamBudget (d : ℕ) (p : EmitRequestState × List EmitGateData) : ℕ :=
  (emitRequestStreamEncoding p).length + (p.2.length + 1) * (emitRequestStreamWidth p + 1) ^ d

/-- The request pass streams two fixed-width records per gate. -/
theorem computableInO_emitRequestsFrom :
    ∃ d : ℕ, ComputableInO (fun p : EmitRequestState × List EmitGateData =>
      emitRequestsFrom p.1.1 p.1.2.2 p.1.2.1 p.2) emitRequestStreamEncoding (encList encBits)
      (emitRequestStreamBudget d) (emitRequestStreamBudget d) := by
  obtain ⟨c, e, h⟩ := ComputableInTimeAndSpace.streamFold_pair_list
    (encIn := emitRequestStreamEncoding) Prod.fst Prod.snd (fun _ => rfl)
    computableInPolyTime_emitRequestNext computableInPolyTime_emitRequestPair
    (g := fun p => emitRequestsFrom p.1.1 p.1.2.2 p.1.2.1 p.2)
    (fun p => emitRequestsFrom_stream p.1.1 p.1.2.2 p.1.2.1 p.2)
    (lMax := emitRequestStreamWidth)
    (fun ⟨⟨w, i, m⟩, gs⟩ j hj => by
      rw [emitRequest_streamState w i m j gs hj]
      have hh := length_encNat_mono (Nat.add_le_add_left hj i)
      change (encNat (i + j)).length ≤ (encNat (i + gs.length)).length at hh
      simp only [emitRequestStreamWidth, emitRequestStateEncoding, length_encPair]
      change 2 * (encUnary w).length + 1 + (2 * (encNat (i + j)).length + 1 + (encNat m).length)
        ≤ 2 * (encUnary w).length + 1 + (2 * (encNat (i + gs.length)).length + 1 + (encNat m).length) + _
      omega)
    (fun p _ hj => (le_listMax (f := fun g => (emitGateDataEncoding g).length)
      (List.getElem_mem hj)).trans (Nat.le_add_left _ _))
  let d := e + 1
  let P := fun p : EmitRequestState × List EmitGateData => (emitRequestStreamWidth p + 1) ^ d
  let T := emitRequestStreamBudget d
  have hT_eq (p : EmitRequestState × List EmitGateData) :
      T p = (emitRequestStreamEncoding p).length + (p.2.length + 1) * P p := rfl
  have hP (p : EmitRequestState × List EmitGateData) : emitRequestStreamWidth p + 1 ≤ P p :=
    Nat.le_self_pow (by dsimp [d]; omega) _
  have hE (p : EmitRequestState × List EmitGateData) : (emitRequestStreamWidth p + 1) ^ e ≤ P p :=
    Nat.pow_le_pow_right (by omega) (by dsimp [d]; omega)
  have hPW (p : EmitRequestState × List EmitGateData) : P p ≤ (p.2.length + 1) * P p :=
    Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨d, ComputableInO.of_bounds h (c + 18) (T := T) (S := T) ?_ ?_ ?_⟩
  · intro p
    have hm := Nat.mul_le_mul_left (p.2.length + 1) (hE p)
    exact Nat.mul_le_mul (by omega) (by rw [hT_eq]; omega)
  · intro p
    have hm := (hE p).trans (hPW p)
    exact Nat.mul_le_mul (by omega) (by rw [hT_eq]; omega)
  · intro p
    have hsize : p.1.1 ≤ emitRequestStreamWidth p := by
      simp [emitRequestStreamWidth, emitRequestStateEncoding, encUnary_apply]
      omega
    have hwidth := hP p
    have he := length_encList_le encBits (emitRequestsFrom p.1.1 p.1.2.2 p.1.2.1 p.2)
      (fun r hr => by rw [encBits_apply, emitRequestsFrom_width _ _ _ _ r hr])
    rw [emitRequestsFrom_length] at he
    have hm := Nat.mul_le_mul_left (2 * p.2.length)
      (show 2 * (3 * p.1.1 + 1) + 1 ≤ 9 * P p by omega)
    have hc : (2 * p.2.length) * (9 * P p) = 18 * (p.2.length * P p) := by ring
    rw [hc] at hm
    have hT : p.2.length * P p ≤ T p + 1 := by
      have hle := Nat.mul_le_mul_right (P p) (show p.2.length ≤ p.2.length + 1 by omega)
      rw [hT_eq]
      omega
    exact he.trans (hm.trans (Nat.mul_le_mul (by omega) hT))

abbrev EmitMergedInput := ℕ × List Bool × List EmitGateData

abbrev emitMergedInputEncoding : EmitMergedInput ↪ List Bool :=
  encPair encUnary (encPair encBits (encList emitGateDataEncoding))

def emitMergedValueInput (p : EmitMergedInput) : EmitValueState × List Bool :=
  ((p.1, 0), p.2.1 ++ [false])

def emitMergedRequestInput (p : EmitMergedInput) : EmitRequestState × List EmitGateData :=
  ((p.1, 0, p.2.1.length), p.2.2)

def emitMergedData (p : EmitMergedInput) : List (List Bool) :=
  emitValuesFrom p.1 0 (p.2.1 ++ [false]) ++ emitRequestsFrom p.1 p.2.1.length 0 p.2.2

theorem emitMerged_eq_data (w : ℕ) (v : List Bool) (gs : List LayerGate) :
    emitMerged w v gs = emitMergedData (w, v, gs.map emitGateData) :=
  emitMerged_eq_streams w v gs

theorem computableInO_emitMergedValueInput :
    ComputableInO emitMergedValueInput emitMergedInputEncoding emitValueStreamEncoding
      (fun p => (emitMergedInputEncoding p).length) (fun p => (emitMergedInputEncoding p).length) := by
  let E := encPair encBits (encList emitGateDataEncoding)
  have hw := ComputableInO.fst encUnary E
  have hv := (ComputableInO.snd encUnary E).fst'
  have hzero := ComputableInO.const (encIn := emitMergedInputEncoding) (encMid := encNat) 0
  have hxs := hv.bitsAppend' (ComputableInO.const [false])
  have hl := ComputableInDegree.bitsToList.inO_one.comp_linear hxs
  refine (((hw.prod hzero).prod hl).of_enc_eq fun _ => rfl).mono 4 (fun _ => ?_) (fun _ => ?_)
  all_goals unfold emitMergedInputEncoding; dsimp [E]; omega

theorem computableInO_emitMergedRequestInput :
    ComputableInO emitMergedRequestInput emitMergedInputEncoding emitRequestStreamEncoding
      (fun p => (emitMergedInputEncoding p).length) (fun p => (emitMergedInputEncoding p).length) := by
  let E := encPair encBits (encList emitGateDataEncoding)
  have hw := ComputableInO.fst encUnary E
  have hp := ComputableInO.snd encUnary E
  have hzero := ComputableInO.const (encIn := emitMergedInputEncoding) (encMid := encNat) 0
  have hm := ComputableInO.lengthNat.comp_linear hp.fst'
  refine (((hw.prod (hzero.prod hm)).prod hp.snd').of_enc_eq fun _ => rfl).mono 4
    (fun _ => ?_) (fun _ => ?_)
  all_goals unfold emitMergedInputEncoding; dsimp [E]; omega

def emitMergedBudget (dv dr : ℕ) (p : EmitMergedInput) : ℕ :=
  ((emitMergedInputEncoding p).length + emitValueStreamBudget dv (emitMergedValueInput p)) +
    ((emitMergedInputEncoding p).length + emitRequestStreamBudget dr (emitMergedRequestInput p))

/-- The complete evaluator record emission from decoded gates. Its two streams advance the value
and gate indices once per token, with each round bounded by the binary record widths. -/
theorem computableInO_emitMergedData :
    ∃ dv dr : ℕ, ComputableInO emitMergedData emitMergedInputEncoding (encList encBits)
      (emitMergedBudget dv dr) (emitMergedBudget dv dr) := by
  obtain ⟨dv, hv⟩ := computableInO_emitValuesFrom
  obtain ⟨dr, hr⟩ := computableInO_emitRequestsFrom
  refine ⟨dv, dr, (hv.comp' computableInO_emitMergedValueInput).append
    (hr.comp' computableInO_emitMergedRequestInput) (fun p => ?_)⟩
  rw [emitMergedData, encList_append]
  rfl

end PCP.BGHSV05
