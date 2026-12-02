import PCP.BGHSV05.Machine.LayeredEval.FrontierFetch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Streaming
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite

/-! The slot-ordered evaluator's final gate application pass. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM LayerFetch

theorem applyCode_capped (code : ℕ) (a b : Bool) :
    applyCode (min code 7) a b = applyCode code a b := by
  rcases le_or_gt code 7 with h | h
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right h.le]
    obtain ⟨k, rfl⟩ : ∃ k, code = k + 8 := ⟨code - 8, by omega⟩
    rfl

theorem foldl_accStep8 (bits : List Bool) (init : Fin 8) :
    bits.foldl accStep8 init = accFold8 init bits := by
  induction bits generalizing init with
  | nil => rfl
  | cons b bits ih => exact ih (accStep8 init b)

noncomputable def applyRecordEncoding : (Fin 8 × Bool) ↪ List Bool :=
  encPair (encFinite (Fin 8)) encBool

def readApplyRecord (w : ℕ) (bits : List Bool) : Fin 8 × Bool :=
  (accFold8 0 ((bits.drop (2 * w)).take w), bits.getLastD false)

theorem computableInO_readApplyRecord :
    ComputableInO (fun p : ℕ × List Bool => readApplyRecord p.1 p.2)
      (encPair encUnary encBits) applyRecordEncoding
      (fun p => (encPair encUnary encBits p).length)
      (fun p => (encPair encUnary encBits p).length) := by
  open ComputableInDegree in
  have hw := fst encUnary encBits
  have hb := snd encUnary encBits
  have h2w := unaryAdd (d := 1) (e := 1) hw hw le_rfl le_rfl
  have hfield := bitsTake.comp ((bitsDrop.comp (hb.prod h2w)).prod hw)
  have hfold := (ComputableInO.foldl_bits_finite (encFinite (Fin 8)) accStep8 0)
  have hcap : ComputableInDegree (fun bits => bits.foldl accStep8 0)
      encBits (encFinite (Fin 8)) 1 1 :=
    hfold.computableInDegree .self ⟨0, fun _ => by simp⟩ le_rfl
  have hlast := (optionGetD encBool false).comp (bitsGetLast?.comp hb)
  refine (((hcap.comp hfield).prod hlast).inO_one).of_enc_eq fun p => ?_
  simp [readApplyRecord, applyRecordEncoding, foldl_accStep8, Nat.two_mul,
    List.getLastD_eq_getLast?]

/-- The pending state is empty before a gate or holds its opcode and first argument. -/
abbrev ApplyPending := Option (Fin 8 × Bool)

def applyNext (p : ApplyPending × (Fin 8 × Bool)) : ApplyPending :=
  match p.1 with
  | none => some p.2
  | some _ => none

def applyEmit (p : ApplyPending × (Fin 8 × Bool)) : List Bool :=
  match p.1 with
  | none => []
  | some (code, first) => [applyCode code.val first p.2.2]

theorem readApplyRecord_eq (w : ℕ) (r : List Bool) (hw : r.length = 3 * w + 1) :
    (readApplyRecord w r).1.val = min (recF2 w r) 7 ∧
      (readApplyRecord w r).2 = recVal3 w r := by
  constructor
  · exact accFold8_zero_val _
  · simp [readApplyRecord, recVal3, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, hw,
      List.getD_eq_getElem?_getD]

noncomputable def applyStateEncoding : (ℕ × ApplyPending) ↪ List Bool :=
  encPair encUnary (encOption applyRecordEncoding)

def applyStreamNext (p : (ℕ × ApplyPending) × List Bool) : ℕ × ApplyPending :=
  (p.1.1, applyNext (p.1.2, readApplyRecord p.1.1 p.2))

def applyStreamEmit (p : (ℕ × ApplyPending) × List Bool) : List Bool :=
  applyEmit (p.1.2, readApplyRecord p.1.1 p.2)

theorem computableInPolyTime_applyStreamCallbacks :
    ComputableInPolyTime applyStreamNext (encPair applyStateEncoding encBits)
        applyStateEncoding ∧
      ComputableInPolyTime applyStreamEmit (encPair applyStateEncoding encBits)
        (encList encBool) := by
  open ComputableInPolyTime in
  have hs := fst applyStateEncoding encBits
  have hr := snd applyStateEncoding encBits
  have hw := (fst encUnary (encOption applyRecordEncoding)).comp hs
  have hp := (snd encUnary (encOption applyRecordEncoding)).comp hs
  have hread := computableInO_readApplyRecord.computableInDegree .self .self le_rfl
  have hi := hp.prod (hread.computableInPolyTime.comp (hw.prod hr))
  have hn := (ComputableInDegree.of_finite
    (encIn := encPair (encOption applyRecordEncoding) applyRecordEncoding)
    (encMid := encOption applyRecordEncoding) applyNext).computableInPolyTime
  have he := (ComputableInDegree.of_finite
    (encIn := encPair (encOption applyRecordEncoding) applyRecordEncoding)
    (encMid := encList encBool) applyEmit).computableInPolyTime
  exact ⟨hw.prod (hn.comp hi), he.comp hi⟩

theorem encList_applyCoded_stream (w : ℕ) (rs : List (List Bool))
    (hw : ∀ r ∈ rs, r.length = 3 * w + 1) :
    encList encBool (applyCoded (rs.map (decodeBody w))) =
      streamEmit applyStreamNext (fun p => encList encBool (applyStreamEmit p)) (w, none) rs := by
  induction rs using List.twoStepInduction with
  | nil => rfl
  | singleton r => rfl
  | cons_cons r s rs ih _ =>
    have hr := readApplyRecord_eq w r (hw r (by simp))
    have hs := readApplyRecord_eq w s (hw s (by simp))
    have htail : ∀ x ∈ rs, x.length = 3 * w + 1 :=
      fun x hx => hw x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, decodeBody, applyCoded, streamEmit, applyStreamNext,
      applyStreamEmit, applyNext, applyEmit, encList_nil, List.nil_append]
    rw [encList_cons, encList_cons, hr.1, hr.2, hs.2, applyCode_capped, ih htail]
    simp only [encList_nil, List.append_nil]
    rfl

/-- Slot-ordered raw records of a common width. -/
def ApplyInput :=
  {p : ℕ × List (List Bool) // ∀ r ∈ p.2, r.length = 3 * p.1 + 1}

noncomputable def applyInputEncoding : ApplyInput ↪ List Bool :=
  (⟨fun x : ApplyInput => ((x.val.1, (none : ApplyPending)), x.val.2), by
    intro a b h
    exact Subtype.ext (Prod.ext (congrArg (fun p => p.1.1) h) (congrArg (fun p => p.2) h))⟩ :
      ApplyInput ↪ (ℕ × ApplyPending) × List (List Bool)).trans
    (encPair applyStateEncoding (encList encBits))

/-- The apply pass streams one output bit per complete pair of slot records. -/
theorem computableInTimeAndSpace_applyCoded :
    ∃ c d K : ℕ, ComputableInTimeAndSpace
      (fun x : ApplyInput => applyCoded (x.val.2.map (decodeBody x.val.1)))
      applyInputEncoding (encList encBool)
      (fun x => c * ((applyInputEncoding x).length +
        (x.val.2.length + 1) * (3 * x.val.1 + K + 2) ^ d + 1))
      (fun x => c * ((3 * x.val.1 + K + 2) ^ d + 1)) := by
  classical
  let K := (Finset.univ : Finset ApplyPending).sup
    fun p => (encOption applyRecordEncoding p).length
  obtain ⟨c, d, h⟩ := ComputableInTimeAndSpace.streamFold_pair_list
    (encIn := applyInputEncoding) (fun x => (x.val.1, none)) (fun x => x.val.2)
    (fun _ => rfl)
    computableInPolyTime_applyStreamCallbacks.1 computableInPolyTime_applyStreamCallbacks.2
    (fun x => encList_applyCoded_stream _ _ x.property)
    (lMax := fun x => 3 * x.val.1 + K + 1)
    (fun x j hj => by
      let st := streamState (x.val.1, none) applyStreamNext x.val.2 j
      have hwidth : st.1 = x.val.1 := by
        dsimp only [st]
        induction j with
        | zero => rfl
        | succ j ih =>
            rw [streamState_succ]
            · exact ih (Nat.le_of_succ_le hj)
            · omega
      have hk : (encOption applyRecordEncoding st.2).length ≤ K :=
        Finset.le_sup (f := fun p => (encOption applyRecordEncoding p).length)
          (Finset.mem_univ st.2)
      change (encPair encUnary (encOption applyRecordEncoding) st).length ≤ _
      rw [length_encPair, encUnary_apply, List.length_replicate, hwidth]
      omega)
    (fun x _ _ => by
      rw [encBits_apply, x.property _ (List.getElem_mem _)]
      omega)
  exact ⟨c, d, K, h⟩

theorem length_applyCoded_le (rs : List (ℕ × ℕ × Bool)) :
    (applyCoded rs).length ≤ rs.length := by
  induction rs using List.twoStepInduction with
  | nil => simp [applyCoded]
  | singleton r => simp [applyCoded]
  | cons_cons r s rs ih _ =>
    obtain ⟨_, _, _⟩ := r
    obtain ⟨_, _, _⟩ := s
    simp only [applyCoded, List.length_cons]
    omega

/-- Emit the raw value vector within the same quasi-linear budget as the record scan. -/
theorem computableInO_applyCoded :
    ∃ d K : ℕ, ComputableInO
      (fun x : ApplyInput => applyCoded (x.val.2.map (decodeBody x.val.1)))
      applyInputEncoding encBits
      (fun x => (applyInputEncoding x).length +
        (x.val.2.length + 1) * (3 * x.val.1 + K + 2) ^ d)
      (fun x => (applyInputEncoding x).length +
        (x.val.2.length + 1) * (3 * x.val.1 + K + 2) ^ d) := by
  obtain ⟨c, d, K, h⟩ := computableInTimeAndSpace_applyCoded
  let T (x : ApplyInput) := (applyInputEncoding x).length +
    (x.val.2.length + 1) * (3 * x.val.1 + K + 2) ^ d
  have hdom (x : ApplyInput) : (3 * x.val.1 + K + 2) ^ d ≤ T x := by
    unfold T
    exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos x.val.2.length)).trans (Nat.le_add_left _ _)
  have hlen (x : ApplyInput) : x.val.2.length ≤ T x := by
    unfold T
    have hp : 1 ≤ (3 * x.val.1 + K + 2) ^ d := Nat.one_le_pow _ _ (by omega)
    exact (Nat.le_succ x.val.2.length).trans
      ((Nat.le_mul_of_pos_right _ hp).trans (Nat.le_add_left _ _))
  have hframe (bits : List Bool) : (encList encBool bits).length = 3 * bits.length := by
    induction bits with
    | nil => rfl
    | cons b rest ih =>
      rw [encList_cons, List.length_append, length_frame, ih]
      change 2 * 1 + 1 + 3 * rest.length = 3 * (rest.length + 1)
      omega
  have hframed := ComputableInO.of_bounds (T := T) (S := T) h (c + 3)
    (fun x => Nat.mul_le_mul (by omega) le_rfl)
    (fun x => Nat.mul_le_mul (by omega) (Nat.succ_le_succ (hdom x)))
    (fun x => by
      rw [hframe]
      have hout := length_applyCoded_le (x.val.2.map (decodeBody x.val.1))
      rw [List.length_map] at hout
      exact Nat.mul_le_mul (by omega) (by have := hlen x; omega))
  exact ⟨d, K, ComputableInDegree.listToBits.inO_one.comp_linear hframed⟩

end PCP.BGHSV05
