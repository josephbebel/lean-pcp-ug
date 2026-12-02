import PCP.BGHSV05.Machine.LayeredEval.Merged
import PCP.BGHSV05.Machine.LayeredEval.FrontierCost
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamFold

/-! The fetch pass's fixed-width record operations. -/

namespace PCP.BGHSV05.LayerFetch

/-! ### 1.1 The saturating accumulator, capped at seven -/

/-- One big-endian step of the saturating accumulator: shift in `b`, then cap at `7`. -/
def accStep8 (v : Fin 8) (b : Bool) : Fin 8 :=
  ⟨min (2 * v.val + (if b then 1 else 0)) 7, by omega⟩

/-- Read a big-endian bit field into the saturating accumulator. -/
def accFold8 (v : Fin 8) : List Bool → Fin 8
  | [] => v
  | b :: bs => accFold8 (accStep8 v b) bs

@[simp] theorem accFold8_nil (v : Fin 8) : accFold8 v [] = v := rfl

@[simp] theorem accFold8_cons (v : Fin 8) (b : Bool) (bs : List Bool) :
    accFold8 v (b :: bs) = accFold8 (accStep8 v b) bs := rfl

/-- The cap commutes with shifting in a further field, because one shift already overflows it. -/
theorem min_cap_mul_add {C x P R : ℕ} (hP : 1 ≤ P) :
    min (min x C * P + R) C = min (x * P + R) C := by
  rcases Nat.lt_or_ge x (C + 1) with h | h
  · rw [Nat.min_eq_left (show x ≤ C by omega)]
  · have hxP : C ≤ x * P := by nlinarith
    have hCP : C ≤ C * P := by nlinarith
    rw [Nat.min_eq_right (show C ≤ x by omega)]
    omega

/-- **The accumulator computes the capped field value.** -/
theorem accFold8_val (v : Fin 8) (bs : List Bool) :
    (accFold8 v bs).val = min (v.val * 2 ^ bs.length + recordVal bs) 7 := by
  induction bs generalizing v with
  | nil =>
      have hv := v.isLt
      simp only [accFold8_nil, List.length_nil, pow_zero, Nat.mul_one, recordVal_nil, Nat.add_zero]
      omega
  | cons b bs ih =>
      have hP : 1 ≤ 2 ^ bs.length := Nat.one_le_two_pow
      have hstep : (accStep8 v b).val = min (2 * v.val + (if b then 1 else 0)) 7 := rfl
      have hexp : v.val * 2 ^ (b :: bs).length + recordVal (b :: bs)
          = (2 * v.val + (if b then 1 else 0)) * 2 ^ bs.length + recordVal bs := by
        simp only [List.length_cons, recordVal_cons, Nat.pow_succ]
        cases b <;> simp <;> ring
      rw [accFold8_cons, ih, hstep, hexp]
      exact min_cap_mul_add hP

/-- The accumulator, started at zero, is exactly `min (recordVal bs) 7`. -/
theorem accFold8_zero_val (bs : List Bool) :
    (accFold8 0 bs).val = min (recordVal bs) 7 := by
  have h := accFold8_val 0 bs
  simpa using h

/-- **The opcode test, exactly.**  `valueCode = 6` is below the cap, so capping at `7` decides
equality with it on every field, however wide and whatever it holds. -/
theorem min_seven_eq_six_iff (n : ℕ) : min n 7 = 6 ↔ n = 6 := by
  omega

/-! ### 1.2 A record's fields are its own bits -/

/-- `recordVal` is injective on lists of a common length. -/
theorem eq_of_recordVal_eq : ∀ a b : List Bool, a.length = b.length →
    recordVal a = recordVal b → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: a, y :: b, hlen, hval => by
      have hl : a.length = b.length := by simpa using hlen
      have hva : recordVal a < 2 ^ a.length := recordVal_lt a
      have hvb : recordVal b < 2 ^ b.length := recordVal_lt b
      simp only [recordVal_cons, hl] at hval
      have hxy : x = y := by
        cases x <;> cases y <;> simp_all
        omega
      subst hxy
      have : recordVal a = recordVal b := by cases x <;> simp_all
      rw [eq_of_recordVal_eq a b hl this]

/-- **A fixed-width field is its own big-endian encoding.** -/
theorem binBE_recordVal (bs : List Bool) : binBE bs.length (recordVal bs) = bs := by
  refine eq_of_recordVal_eq _ _ (length_binBE _ _) ?_
  exact recordVal_binBE _ _ (recordVal_lt bs)

theorem binBE_recordVal_of_length {w : ℕ} {bs : List Bool} (h : bs.length = w) :
    binBE w (recordVal bs) = bs := by
  rw [← h]; exact binBE_recordVal bs

/-- **What a request record becomes**: its own three fields with the first two swapped, then the
carry.  The machine therefore only copies bits. -/
theorem mkRec3_fields {w : ℕ} {r : List Bool} (hr : r.length = 3 * w + 1) (cur : Bool) :
    mkRec3 w (recField1 w r) (recField0 w r) (recF2 w r) cur
      = (r.drop w).take w ++ ((r.take w) ++ ((r.drop (2 * w)).take w ++ [cur])) := by
  have h0 : (r.take w).length = w := by simp [List.length_take, hr]; omega
  have h1 : ((r.drop w).take w).length = w := by simp [List.length_take, hr]; omega
  have h2 : ((r.drop (2 * w)).take w).length = w := by simp [List.length_take, hr]; omega
  simp only [mkRec3, recField0, recField1, recF2, List.append_assoc,
    binBE_recordVal_of_length h1, binBE_recordVal_of_length h0,
    binBE_recordVal_of_length h2]

/-! ### 1.3 One record of the fold -/

@[simp] theorem fetchStream_nil (w : ℕ) (cur : Bool) : fetchStream w cur [] = [] := rfl

theorem fetchStream_cons (w : ℕ) (cur : Bool) (r : List Bool) (rest : List (List Bool)) :
    fetchStream w cur (r :: rest)
      = if recF2 w r = valueCode then fetchStream w (recVal3 w r) rest
        else mkRec3 w (recField1 w r) (recField0 w r) (recF2 w r) cur
              :: fetchStream w cur rest := rfl

open Turing.MultiTapeTM

/-- Recognize the value opcode in a big-endian bit field. -/
def valueOpcodeT : Transducer Bool (Fin 8) where
  q₀ := 0
  step state bit := (accStep8 state bit, [])
  final state := [state.val == valueCode]
  length_step_le := by simp
  length_final_le := by simp

theorem valueOpcodeT_run (state : Fin 8) (bits : List Bool) :
    valueOpcodeT.run state bits = [(accFold8 state bits).val == valueCode] := by
  induction bits generalizing state with
  | nil => rfl
  | cons bit rest ih => simpa [valueOpcodeT, Transducer.run] using ih (accStep8 state bit)

theorem computableInO_valueOpcode :
    ComputableInO (fun bits => decide (recordVal bits = valueCode)) encBits encBool
      List.length List.length := by
  refine (ComputableInDegree.of_transducer valueOpcodeT ?_).inO_one
  intro bits
  rw [valueOpcodeT_run]
  change encBool (decide (recordVal bits = valueCode)) =
    [(accFold8 0 bits).val == valueCode]
  rw [accFold8_zero_val]
  change [decide (recordVal bits = 6)] = [decide (min (recordVal bits) 7 = 6)]
  simp only [min_seven_eq_six_iff]

/-- One fetch step on a raw record and its incoming carry. -/
def frontierFetchRecord (p : ℕ × Bool × List Bool) : Bool × List Bool :=
  let (width, carry, bits) := p
  let op := (bits.drop (2 * width)).take width
  if recordVal op = valueCode then (bits.getLastD false, [])
  else (carry, (bits.drop width).take width ++ (bits.take width ++ (op ++ [carry])))

/-- The raw record operation agrees with the fetch specification on fixed-width records. -/
theorem frontierFetchRecord_eq {w : ℕ} {r : List Bool} (hr : r.length = 3 * w + 1)
    (cur : Bool) :
    frontierFetchRecord (w, cur, r) =
      if recF2 w r = valueCode then (recVal3 w r, [])
      else (cur, mkRec3 w (recField1 w r) (recField0 w r) (recF2 w r) cur) := by
  have hlast : r.getLastD false = recVal3 w r := by
    rw [recVal3, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, hr]
    simp
  unfold frontierFetchRecord
  change (if recF2 w r = valueCode then (r.getLastD false, []) else _) = _
  rw [hlast, mkRec3_fields hr]

/-- Read and route a single record in time and space linear in its encoded width and bits. -/
theorem computableInO_frontierFetchRecord :
    ComputableInO frontierFetchRecord (encPair encUnary (encPair encBool encBits))
      (encPair encBool encBits)
      (fun p => (encPair encUnary (encPair encBool encBits) p).length)
      (fun p => (encPair encUnary (encPair encBool encBits) p).length) := by
  open ComputableInDegree in
  let input := encPair encUnary (encPair encBool encBits)
  have hw := fst encUnary (encPair encBool encBits)
  have hdata := snd encUnary (encPair encBool encBits)
  have hc := (fst encBool encBits).comp hdata
  have hr := (snd encBool encBits).comp hdata
  have h2w := unaryAdd (d := 1) (e := 1) hw hw le_rfl le_rfl
  have hfirst := bitsTake.comp (hr.prod hw)
  have hsecond := bitsTake.comp ((bitsDrop.comp (hr.prod hw)).prod hw)
  have hop := bitsTake.comp ((bitsDrop.comp (hr.prod h2w)).prod hw)
  have hcond := (computableInO_valueOpcode.computableInDegree .self .self le_rfl).comp hop
  have hlast := (optionGetD encBool false).comp (bitsGetLast?.comp hr)
  have hnil : ComputableInDegree (fun _ => []) input encBits 1 1 :=
    (const []).mono (by decide) (by decide)
  have hbit := (of_finite (encIn := encBool) (encMid := encBits) fun b : Bool => [b]).comp hc
  have hsuffix := bitsAppend (d := 1) (e := 1) hop hbit (by decide) (by decide)
  have hbody := bitsAppend (d := 1) (e := 1) hfirst hsuffix le_rfl le_rfl
  have hout := bitsAppend (d := 1) (e := 1) hsecond hbody le_rfl le_rfl
  have h := hcond.inO_one.ite (hlast.prod hnil).inO_one (hc.prod hout).inO_one
  change ComputableInO _ input _ _ _
  refine (h.mono 2 (fun _ => by simp only [ite_self]; omega)
    (fun _ => by simp only [ite_self]; omega)).of_enc_eq fun p => ?_
  obtain ⟨w, carry, bits⟩ := p
  simp [frontierFetchRecord, Nat.two_mul, List.getLastD_eq_getLast?]

/-- A width, incoming carry, and a list of records of that width. -/
def FetchInput :=
  {p : (ℕ × Bool) × List (List Bool) // ∀ r ∈ p.2, r.length = 3 * p.1.1 + 1}

def fetchInputEncoding : FetchInput ↪ List Bool :=
  (Function.Embedding.subtype _).trans
    (encPair (encPair encUnary encBool) (encList encBits))

def frontierFetchStep (p : (ℕ × Bool) × List Bool) : (ℕ × Bool) × List Bool :=
  let record := frontierFetchRecord (p.1.1, p.1.2, p.2)
  ((p.1.1, record.1), record.2)

theorem frontierFetchStep_poly :
    ComputableInPolyTime frontierFetchStep (encPair (encPair encUnary encBool) encBits)
      (encPair (encPair encUnary encBool) encBits) := by
  open ComputableInPolyTime in
  have hs := fst (encPair encUnary encBool) encBits
  have hr := snd (encPair encUnary encBool) encBits
  have h := computableInO_frontierFetchRecord.computableInDegree .self .self le_rfl
  have hstep := h.computableInPolyTime.comp (hs.fst'.prod (hs.snd'.prod hr))
  exact ((hs.fst'.prod hstep.fst').prod hstep.snd').of_enc_eq fun _ => rfl

theorem encList_fetchStream (w : ℕ) (cur : Bool) (rs : List (List Bool))
    (hwidth : ∀ r ∈ rs, r.length = 3 * w + 1) :
    encList encBool (fetchStream w cur rs).flatten =
      streamEmit (fun p => (frontierFetchStep p).1)
        (fun p => encList encBool (frontierFetchStep p).2) (w, cur) rs := by
  induction rs generalizing cur with
  | nil => rfl
  | cons r rs ih =>
      have hrec := hwidth r List.mem_cons_self
      have htail : ∀ s ∈ rs, s.length = 3 * w + 1 :=
        fun s hs => hwidth s (List.mem_cons_of_mem _ hs)
      simp only [fetchStream_cons, streamEmit, frontierFetchStep, frontierFetchRecord_eq hrec]
      split <;> simp [*, ih _ htail, encList_append] <;> rfl

/-- The fetch pass scans each record once. Its stream state depends on the record
width and carry, and its output is written as the scan advances. -/
theorem computableInTimeAndSpace_fetchStream :
    ∃ c d : ℕ, ComputableInTimeAndSpace
      (fun x : FetchInput => (fetchStream x.val.1.1 x.val.1.2 x.val.2).flatten)
      fetchInputEncoding (encList encBool)
      (fun x => c * ((fetchInputEncoding x).length +
        (x.val.2.length + 1) * (3 * x.val.1.1 + 3) ^ d + 1))
      (fun x => c * ((3 * x.val.1.1 + 3) ^ d + 1)) := by
  have hemit := ComputableInDegree.bitsToList.computableInPolyTime.comp frontierFetchStep_poly.snd'
  exact ComputableInTimeAndSpace.streamFold_pair_list
    (encIn := fetchInputEncoding) (fun x => x.val.1) (fun x => x.val.2) (fun _ => rfl)
    frontierFetchStep_poly.fst' hemit
    (fun x => encList_fetchStream _ _ _ x.property)
    (lMax := fun x => 3 * x.val.1.1 + 2)
    (fun x j hj => by
      have hwidth : (streamState x.val.1 (fun p => (frontierFetchStep p).1) x.val.2 j).1 =
          x.val.1.1 := by
        induction j with
        | zero => rfl
        | succ j ih =>
          rw [streamState_succ]
          · exact ih (Nat.le_of_succ_le hj)
          · omega
      rw [length_encPair, encUnary_apply, List.length_replicate, hwidth]
      change 2 * x.val.1.1 + 1 + 1 ≤ _
      omega)
    (fun x _ _ => by
      rw [encBits_apply, x.property _ (List.getElem_mem _)]
      omega)

/-- The native fetch pass emits raw records for the subsequent sort. -/
theorem computableInO_fetchStream :
    ∃ d : ℕ, ComputableInO
      (fun x : FetchInput => (fetchStream x.val.1.1 x.val.1.2 x.val.2).flatten)
      fetchInputEncoding encBits
      (fun x => (fetchInputEncoding x).length +
        (x.val.2.length + 1) * (3 * x.val.1.1 + 3) ^ d)
      (fun x => (fetchInputEncoding x).length +
        (x.val.2.length + 1) * (3 * x.val.1.1 + 3) ^ d) := by
  obtain ⟨c, d, h⟩ := computableInTimeAndSpace_fetchStream
  let T (x : FetchInput) :=
    (fetchInputEncoding x).length + (x.val.2.length + 1) * (3 * x.val.1.1 + 3) ^ (d + 1)
  have hpow (x : FetchInput) :
      (3 * x.val.1.1 + 3) ^ d ≤ (3 * x.val.1.1 + 3) ^ (d + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hsize (x : FetchInput) : 3 * x.val.1.1 + 3 ≤ (3 * x.val.1.1 + 3) ^ (d + 1) :=
    Nat.le_self_pow (Nat.succ_ne_zero d) _
  have hframed := ComputableInO.of_bounds (T := T) (S := T) h (c + 3)
    (fun x => by
      have hmul := Nat.mul_le_mul_left (x.val.2.length + 1) (hpow x)
      apply Nat.mul_le_mul (by omega)
      dsimp [T]
      omega)
    (fun x => by
      apply Nat.mul_le_mul (by omega)
      have hm := Nat.le_mul_of_pos_left ((3 * x.val.1.1 + 3) ^ (d + 1))
        (Nat.succ_pos x.val.2.length)
      have hp := hpow x
      rw [Nat.succ_eq_add_one] at hm
      dsimp [T]
      omega)
    (fun x => by
      let rs := fetchStream x.val.1.1 x.val.1.2 x.val.2
      have hflat : rs.flatten.length ≤ x.val.2.length * (3 * x.val.1.1 + 1) := by
        rw [List.length_flatten]
        have hsum := List.sum_le_sum (l := rs) (f := List.length)
          (g := fun _ => 3 * x.val.1.1 + 1) (fun r hr =>
            (width_fetchStream _ _ _ _ hr).le)
        have hcount : rs.length ≤ x.val.2.length :=
          length_fetchStream_le x.val.1.1 x.val.1.2 x.val.2
        exact (hsum.trans_eq (by simp)).trans (Nat.mul_le_mul_right _ hcount)
      have hm := Nat.mul_le_mul (Nat.le_succ x.val.2.length)
        ((show 3 * x.val.1.1 + 1 ≤ 3 * x.val.1.1 + 3 by omega).trans (hsize x))
      have hbound : rs.flatten.length ≤ T x := hflat.trans (hm.trans (Nat.le_add_left _ _))
      have henc : (encList encBool rs.flatten).length = 3 * rs.flatten.length := by
        induction rs.flatten with
        | nil => rfl
        | cons bit rest ih =>
            rw [encList_cons, List.length_append, length_frame, ih]
            change 2 * 1 + 1 + 3 * rest.length = 3 * (rest.length + 1)
            omega
      change (encList encBool rs.flatten).length ≤ _
      rw [henc]
      exact Nat.mul_le_mul (by omega) (by omega))
  exact ⟨d + 1, ComputableInDegree.listToBits.inO_one.comp_linear hframed⟩

end PCP.BGHSV05.LayerFetch
