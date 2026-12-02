import Hardness.ThreeLin.RegularFP.EquationCount
import Hardness.ThreeLin.RegularFP.Rot
import UniqueGames.DKKMS.ThreeLinEncoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq

namespace Hardness.ThreeLin.RegFP

open Turing.MultiTapeTM UniqueGames.DKKMS Regular

/-- Skip one unary field and its closing zero. -/
def skipUnaryField (w : List Bool) : List Bool := (w.dropWhile id).tail

theorem skipUnaryField_computableInPolyTime :
    ComputableInPolyTime skipUnaryField encBits encBits := by
  have hdrop := ComputableInPolyTime.dropWhileWithInput (pred := fun _ b => b)
    ComputableInPolyTime.bitsToList (ComputableInPolyTime.snd encBits encBool)
  exact ComputableInPolyTime.listToBits.comp
    ((ComputableInPolyTime.listTail encBool).comp hdrop)

theorem length_iterate_skipUnaryField (i : ℕ) (w : List Bool) :
    ((skipUnaryField^[i]) w).length ≤ w.length := by
  induction i generalizing w with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    apply (ih _).trans
    unfold skipUnaryField
    rw [List.length_tail]
    exact (Nat.sub_le _ _).trans (List.length_dropWhile_le id w)

theorem skipUnaryField_append (n : ℕ) (w : List Bool) :
    skipUnaryField (RawThreeLin.encNat n ++ w) = w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [RawThreeLin.encNat, List.replicate_succ, List.cons_append, skipUnaryField,
      List.dropWhile_cons, id, ite_true] using ih

theorem iterate_skipUnaryField_encNats (i : ℕ) (l : List ℕ) :
    (skipUnaryField^[i]) (RawThreeLin.encNats l) = RawThreeLin.encNats (l.drop i) := by
  induction i generalizing l with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    cases l with
    | nil =>
      change (skipUnaryField^[i]) (RawThreeLin.encNats []) = _
      simp [ih]
    | cons n l =>
      rw [show RawThreeLin.encNats (n :: l) =
        RawThreeLin.encNat n ++ RawThreeLin.encNats l from rfl, skipUnaryField_append, ih]
      rfl

/-- Read the raw 3-Lin wire directly as an unframed bit list. -/
theorem rawWord_computableInPolyTime :
    ComputableInPolyTime RawThreeLin.encode rawEncoding.embedding encBits :=
  ComputableInPolyTime.of_eq fun _ => rfl

theorem rawLength_computableInPolyTime :
    ComputableInPolyTime List.length rawEncoding.embedding encUnary :=
  (equationCount_computableInPolyTime.comp rawWord_computableInPolyTime).of_enc_eq
    fun J => by simp [equationCount_encode]

/-- The raw wire starting at field `p.2`. -/
def rawFieldSuffix (p : RawThreeLin × ℕ) : List Bool :=
  (skipUnaryField^[p.2]) (RawThreeLin.encode p.1)

theorem rawFieldSuffix_computableInPolyTime :
    ComputableInPolyTime rawFieldSuffix (encPair rawEncoding.embedding encUnary) encBits := by
  have hword := rawWord_computableInPolyTime.comp
    (ComputableInPolyTime.fst rawEncoding.embedding encUnary)
  exact ComputableInPolyTime.iterate (ComputableInPolyTime.snd rawEncoding.embedding encUnary)
    hword skipUnaryField_computableInPolyTime hword.polyBounded_length
    (fun p i _ => length_iterate_skipUnaryField i (RawThreeLin.encode p.1))

/-- The numeric value of a unary field. Missing fields have value zero. -/
def rawFieldValue (p : RawThreeLin × ℕ) : ℕ :=
  (rawFieldSuffix p).findIdx (! ·)

theorem rawFieldValue_computableInPolyTime :
    ComputableInPolyTime rawFieldValue (encPair rawEncoding.embedding encUnary) encUnary :=
  ComputableInPolyTime.findIdxWithInput (pred := fun _ b => !b)
    (ComputableInPolyTime.bitsToList.comp rawFieldSuffix_computableInPolyTime) (by fun_prop)

theorem rawFieldValue_eq (J : RawThreeLin) (i : ℕ) :
    rawFieldValue (J, i) = (RawThreeLin.toNats J).getD i 0 := by
  have hfield (n : ℕ) (rest : List Bool) :
      (RawThreeLin.encNat n ++ rest).findIdx (! ·) = n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simpa only [RawThreeLin.encNat, List.replicate_succ, List.cons_append,
        List.findIdx_cons, Bool.not_true, Bool.false_eq_true, ite_false] using
        congrArg (· + 1) ih
  have hhead (l : List ℕ) :
      (RawThreeLin.encNats l).findIdx (! ·) = l.getD 0 0 := by
    cases l with
    | nil => rfl
    | cons n l => exact hfield n (RawThreeLin.encNats l)
  unfold rawFieldValue rawFieldSuffix RawThreeLin.encode
  rw [iterate_skipUnaryField_encNats, hhead]
  simp [List.getD_eq_getElem?_getD]

theorem varN_computableInPolyTime :
    ComputableInPolyTime (fun p : RawThreeLin × ℕ => varN p.1 p.2)
      (encPair rawEncoding.embedding encUnary) encUnary := by
  have hq := ComputableInPolyTime.snd rawEncoding.embedding encUnary
  have hi := ComputableInPolyTime.unary_add' hq
    ((ComputableInPolyTime.unary_div_const 3).comp hq)
  have h := rawFieldValue_computableInPolyTime.comp
    ((ComputableInPolyTime.fst rawEncoding.embedding encUnary).prod hi)
  exact h.of_enc_eq fun p => by
    simp only [Function.comp_apply, rawFieldValue_eq, varN]

/-- Count occurrences of the variable with index `v` before position `o`. -/
theorem rankN_computableInPolyTime :
    ComputableInPolyTime (fun p : RawThreeLin × ℕ × ℕ => rankN p.1 p.2.1 p.2.2)
      (encPair rawEncoding.embedding (encPair encUnary encUnary)) encUnary := by
  let enc := encPair rawEncoding.embedding (encPair encUnary encUnary)
  let test (p : RawThreeLin × ℕ × ℕ) (q : ℕ) := decide (varN p.1 q = p.2.1)
  have hdata := ComputableInPolyTime.fst enc encUnary
  have hJ := (ComputableInPolyTime.fst rawEncoding.embedding (encPair encUnary encUnary)).comp hdata
  have hparams := ComputableInPolyTime.snd rawEncoding.embedding (encPair encUnary encUnary)
  have hv := (ComputableInPolyTime.fst encUnary encUnary).comp (hparams.comp hdata)
  have hq := ComputableInPolyTime.snd enc encUnary
  have htest : ComputableInPolyTime (fun p : (RawThreeLin × ℕ × ℕ) × ℕ => test p.1 p.2)
      (encPair enc encUnary) encBool :=
    ComputableInPolyTime.unary_eq' (varN_computableInPolyTime.comp (hJ.prod hq)) hv
  have ho := (ComputableInPolyTime.snd encUnary encUnary).comp hparams
  have h := ComputableInPolyTime.countPWithInput (test := test)
    (ComputableInPolyTime.range.comp ho) htest
  apply h.of_enc_eq
  rintro ⟨J, v, o⟩
  congr 1
  change rankN J v o = List.countP (fun q => decide (varN J q = v)) (List.range o)
  have hrange : (List.range o).toFinset = Finset.range o := by
    ext i
    simp
  rw [rankN, ← hrange]
  exact (List.nodup_range).card_eq_countP

/-- Search the occurrence numbers for a variable and its rank. A missing match returns the
number of occurrences. -/
def findOccurrence (J : RawThreeLin) (v r : ℕ) : ℕ :=
  (List.range (J.length * 3)).findIdx
    (fun q => decide (varN J q = v) && decide (rankN J v q = r))

theorem occurrenceMatches_computableInPolyTime :
    ComputableInPolyTime (fun p : (RawThreeLin × ℕ × ℕ) × ℕ =>
      decide (varN p.1.1 p.2 = p.1.2.1) && decide (rankN p.1.1 p.1.2.1 p.2 = p.1.2.2))
      (encPair (encPair rawEncoding.embedding (encPair encUnary encUnary)) encUnary) encBool := by
  let enc := encPair rawEncoding.embedding (encPair encUnary encUnary)
  have hdata := ComputableInPolyTime.fst enc encUnary
  have hraw := ComputableInPolyTime.fst rawEncoding.embedding (encPair encUnary encUnary)
  have hparams := ComputableInPolyTime.snd rawEncoding.embedding (encPair encUnary encUnary)
  have hJ := hraw.comp hdata
  have hv := (ComputableInPolyTime.fst encUnary encUnary).comp (hparams.comp hdata)
  have hr := (ComputableInPolyTime.snd encUnary encUnary).comp (hparams.comp hdata)
  have hq := ComputableInPolyTime.snd enc encUnary
  have hvar : ComputableInPolyTime (fun p : (RawThreeLin × ℕ × ℕ) × ℕ => varN p.1.1 p.2)
      (encPair enc encUnary) encUnary :=
    varN_computableInPolyTime.comp (hJ.prod hq)
  have hrank : ComputableInPolyTime (fun p : (RawThreeLin × ℕ × ℕ) × ℕ =>
      rankN p.1.1 p.1.2.1 p.2) (encPair enc encUnary) encUnary :=
    rankN_computableInPolyTime.comp (hJ.prod (hv.prod hq))
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.unary_eq' hvar hv)
    (ComputableInPolyTime.unary_eq' hrank hr)

theorem findOccurrence_computableInPolyTime :
    ComputableInPolyTime (fun p : RawThreeLin × ℕ × ℕ => findOccurrence p.1 p.2.1 p.2.2)
      (encPair rawEncoding.embedding (encPair encUnary encUnary)) encUnary := by
  have hraw := ComputableInPolyTime.fst rawEncoding.embedding (encPair encUnary encUnary)
  let enc := encPair rawEncoding.embedding (encPair encUnary encUnary)
  have hlen : ComputableInPolyTime (fun p : RawThreeLin × ℕ × ℕ => p.1.length * 3)
      enc encUnary :=
    ComputableInPolyTime.unary_mul' (rawLength_computableInPolyTime.comp hraw)
      (ComputableInPolyTime.const 3)
  let positions (p : RawThreeLin × ℕ × ℕ) := List.range (p.1.length * 3)
  have hpositions : ComputableInPolyTime positions enc (encList encUnary) :=
    ComputableInPolyTime.range.comp hlen
  unfold findOccurrence
  exact ComputableInPolyTime.findIdxWithInput (xs := positions)
    (pred := fun p q => decide (varN p.1 q = p.2.1) && decide (rankN p.1 p.2.1 q = p.2.2))
    hpositions occurrenceMatches_computableInPolyTime

theorem findOccurrence_eq {J : RawThreeLin} {v r o : ℕ} (ho : o < J.length * 3)
    (hv : varN J o = v) (hr : rankN J v o = r)
    (hfirst : ∀ q < o, ¬ (varN J q = v ∧ rankN J v q = r)) :
    findOccurrence J v r = o := by
  unfold findOccurrence
  apply (List.findIdx_eq (by simpa using ho)).mpr
  constructor
  · simp [hv, hr]
  · intro q hq
    simpa using hfirst q hq

/-- Evaluate a dart rotation on occurrence numbers using a polynomial-time evaluator of the
underlying expander rotation on numbered vertices and labels. -/
theorem rotNum_computableInPolyTime (E : Regular.ExpanderFamily)
    (rotate : ℕ → ℕ × ℕ → ℕ × ℕ)
    (hrotate : ∀ (c : ℕ) (r : Fin c) (l : Fin E.degree),
      rotate c (r, l) = ((E.rot c (r, l)).1.val, (E.rot c (r, l)).2.val))
    (hcost : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => rotate p.1 p.2)
      (encPair encUnary (encPair encUnary encUnary)) (encPair encUnary encUnary)) :
    ComputableInPolyTime (fun p : RawThreeLin × ℕ × ℕ => rotNum E p.1 p.2.1 p.2.2)
      (encPair rawEncoding.embedding (encPair encUnary encUnary)) (encPair encUnary encUnary) := by
  let enc := encPair rawEncoding.embedding (encPair encUnary encUnary)
  have hJ := ComputableInPolyTime.fst rawEncoding.embedding (encPair encUnary encUnary)
  have hparams := ComputableInPolyTime.snd rawEncoding.embedding (encPair encUnary encUnary)
  have ho := (ComputableInPolyTime.fst encUnary encUnary).comp hparams
  have hj := (ComputableInPolyTime.snd encUnary encUnary).comp hparams
  let v (p : RawThreeLin × ℕ × ℕ) := varN p.1 p.2.1
  have hv : ComputableInPolyTime v enc encUnary :=
    varN_computableInPolyTime.comp (hJ.prod ho)
  have hlen : ComputableInPolyTime (fun p : RawThreeLin × ℕ × ℕ => p.1.length * 3)
      enc encUnary :=
    ComputableInPolyTime.unary_mul' (rawLength_computableInPolyTime.comp hJ)
      (ComputableInPolyTime.const 3)
  have hcount : ComputableInPolyTime (fun p : RawThreeLin × ℕ × ℕ =>
      rankN p.1 (v p) (p.1.length * 3)) enc encUnary :=
    rankN_computableInPolyTime.comp (hJ.prod (hv.prod hlen))
  have hrank : ComputableInPolyTime (fun p : RawThreeLin × ℕ × ℕ =>
      rankN p.1 (v p) p.2.1) enc encUnary :=
    rankN_computableInPolyTime.comp (hJ.prod (hv.prod ho))
  let partner (p : RawThreeLin × ℕ × ℕ) :=
    rotate (rankN p.1 (v p) (p.1.length * 3)) (rankN p.1 (v p) p.2.1, p.2.2)
  have hpartner : ComputableInPolyTime partner enc (encPair encUnary encUnary) :=
    hcost.comp (hcount.prod (hrank.prod hj))
  have hfind : ComputableInPolyTime (fun p : RawThreeLin × ℕ × ℕ =>
      findOccurrence p.1 (v p) (partner p).1) enc encUnary :=
    findOccurrence_computableInPolyTime.comp (hJ.prod (hv.prod hpartner.fst'))
  let valid (p : RawThreeLin × ℕ × ℕ) :=
    decide (p.2.1 < p.1.length * 3) && decide (p.2.2 < E.degree)
  have hvalid : ComputableInPolyTime valid enc encBool :=
    ComputableInPolyTime.bool_and' (ComputableInPolyTime.unary_lt' ho hlen)
      (ComputableInPolyTime.unary_lt' hj (ComputableInPolyTime.const E.degree))
  apply (ComputableInPolyTime.ite' hvalid (hfind.prod hpartner.snd')
    (ComputableInPolyTime.const (0, 0))).of_enc_eq
  rintro ⟨J, o, j⟩
  change encPair encUnary encUnary (rotNum E J o j) =
    encPair encUnary encUnary (if valid (J, o, j) then
      (findOccurrence J (v (J, o, j)) (partner (J, o, j)).1, (partner (J, o, j)).2)
      else (0, 0))
  congr 1
  by_cases h : o < J.length * 3 ∧ j < E.degree
  · obtain ⟨hlabel, hpos, hvar, hr, hmin⟩ := rotNum_spec J E rotate hrotate h.1 h.2
    simp only [valid, h.1, h.2, decide_true, Bool.and_self, ite_true]
    exact Prod.ext (findOccurrence_eq hpos hvar hr hmin).symm hlabel
  · have hn : valid (J, o, j) = false := by simpa [valid] using h
    simp [hn, rotNum, h]

/-- The leading bit of field `4e + 3` is the right-hand side of raw equation `e`.
Past the end of the input, it is zero, as for the regularizer's added equations. -/
def rawRhsBit (p : RawThreeLin × ℕ) : Bool :=
  (rawFieldSuffix (p.1, 4 * p.2 + 3)).headD false

theorem rawRhsBit_computableInPolyTime :
    ComputableInPolyTime rawRhsBit (encPair rawEncoding.embedding encUnary) encBool := by
  have he := ComputableInPolyTime.snd rawEncoding.embedding encUnary
  have hindex := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) he)
    (ComputableInPolyTime.const 3)
  have hskip := rawFieldSuffix_computableInPolyTime.comp
    ((ComputableInPolyTime.fst rawEncoding.embedding encUnary).prod hindex)
  exact ComputableInPolyTime.listHeadDWithInput
    (ComputableInPolyTime.bitsToList.comp hskip) (ComputableInPolyTime.const false)

theorem rawRhsBit_eq (J : RawThreeLin) (e : ℕ) :
    rawRhsBit (J, e) = if h : e < J.length then (J.get ⟨e, h⟩).2.2.2 else false := by
  unfold rawRhsBit rawFieldSuffix RawThreeLin.encode
  rw [iterate_skipUnaryField_encNats]
  have hhead (l : List ℕ) : (RawThreeLin.encNats l).headD false =
      decide (0 < l.getD 0 0) := by
    rcases l with _ | ⟨_ | n, l⟩ <;> rfl
  rw [hhead, show ((RawThreeLin.toNats J).drop (4 * e + 3)).getD 0 0 =
      (RawThreeLin.toNats J).getD (4 * e + 3) 0 by simp [List.getD_eq_getElem?_getD]]
  split_ifs with he
  · rw [RawThreeLin.toNats, getD_flatMap_eqNats J e he 3 (by decide)]
    change decide (0 < (J.get ⟨e, he⟩).2.2.2.toNat) = _
    cases (J.get ⟨e, he⟩).2.2.2 <;> rfl
  · have hle : (RawThreeLin.toNats J).length ≤ 4 * e + 3 := by
      rw [length_toNats]
      omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hle]

theorem regOut_rhsBit_computableInPolyTime (E : Regular.ExpanderFamily) :
    ComputableInPolyTime (fun p : RawThreeLin × ℕ => bitAt (regOut E p.1).rhsBits p.2)
      (encPair rawEncoding.embedding encUnary) encBool := by
  apply rawRhsBit_computableInPolyTime.of_enc_eq
  rintro ⟨J, e⟩
  congr 1
  rw [rawRhsBit_eq]
  by_cases he : e < (regOut E J).m
  · exact (bitAt_ofFn _ ⟨e, he⟩).trans (rhs_regOut E J ⟨e, he⟩)
  · have hraw : ¬e < J.length := by
      intro h
      apply he
      simpa only [regOut_m, eREq_main] using ((eREq E J) (.inl ⟨e, h⟩)).isLt
    have hout : (regOut E J).rhsBits.length ≤ e := by
      simpa [BundledThreeLin.rhsBits] using Nat.le_of_not_gt he
    simp [bitAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none hout, hraw]

theorem regOut_sizes_computableInPolyTime (E : Regular.ExpanderFamily) :
    ComputableInPolyTime (fun J => (regOut E J).n) rawEncoding.embedding encUnary ∧
    ComputableInPolyTime (fun J => (regOut E J).m) rawEncoding.embedding encUnary := by
  have hlen := rawLength_computableInPolyTime
  constructor
  · simpa only [regOut_n, nRV_eq] using
      ComputableInPolyTime.unary_mul' hlen (ComputableInPolyTime.const (cRV E.degree))
  · simpa only [regOut_m, nREq_eq] using
      ComputableInPolyTime.unary_mul' hlen (ComputableInPolyTime.const (cEq E.degree))

/-- A unary length and a polynomial-time bit query generate the entire dense table. -/
theorem table_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {word : α → List Bool}
    (hlen : ComputableInPolyTime (fun a => (word a).length) enc encUnary)
    (hbit : ComputableInPolyTime (fun p : α × ℕ => bitAt (word p.1) p.2)
      (encPair enc encUnary) encBool) :
    ComputableInPolyTime word enc encBits := by
  apply (ComputableInPolyTime.mapToBitsWithInput (f := fun a => bitAt (word a))
    (ComputableInPolyTime.range.comp hlen) hbit).of_enc_eq
  intro a
  change word a = (List.range (word a).length).map (bitAt (word a))
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [bitAt, List.getD_eq_getElem?_getD, hi]

/-- Compile the regularizer's output from incidence queries. -/
theorem regOut_computableInPolyTime (E : Regular.ExpanderFamily)
    (hvars : ComputableInPolyTime
      (fun p : RawThreeLin × ℕ => bitAt (regOut E p.1).varsBits p.2)
        (encPair rawEncoding.embedding encUnary) encBool) :
    ComputableInPolyTime (regOut E) rawEncoding.embedding bundledThreeLinEncoding.embedding := by
  obtain ⟨hn, hm⟩ := regOut_sizes_computableInPolyTime E
  let vars (J : RawThreeLin) := (regOut E J).varsBits
  let rhs (J : RawThreeLin) := (regOut E J).rhsBits
  have hvl : ComputableInPolyTime (fun J => (vars J).length) rawEncoding.embedding encUnary := by
    simpa only [vars, BundledThreeLin.varsBits, List.length_ofFn] using
      ComputableInPolyTime.unary_mul' hm hn
  have hrl : ComputableInPolyTime (fun J => (rhs J).length) rawEncoding.embedding encUnary := by
    simpa only [rhs, BundledThreeLin.rhsBits, List.length_ofFn] using hm
  have hv := table_computableInPolyTime (word := vars) hvl hvars
  have hr := table_computableInPolyTime (word := rhs) hrl (regOut_rhsBit_computableInPolyTime E)
  have hu : ComputableInPolyTime unary encUnary encBits :=
    ComputableInPolyTime.of_eq (fun _ => by simp [unary])
  have hp {f g : RawThreeLin → List Bool}
      (hf : ComputableInPolyTime f rawEncoding.embedding encBits)
      (hg : ComputableInPolyTime g rawEncoding.embedding encBits) :
      ComputableInPolyTime (fun J => wirePair (f J) (g J)) rawEncoding.embedding encBits :=
    wirePair_computableInPolyTime.comp (hf.prod hg)
  exact (hp (hu.comp hn) (hp (hu.comp hm) (hp hv hr))).of_enc_eq fun _ => rfl

end Hardness.ThreeLin.RegFP
