import UniqueGames.KMS.Candidate.Enumeration
import UniqueGames.KMS.Encoding.FrontierSourceChecks
import ForMathlib.Complexity.RadixDigits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq

namespace UniqueGames.KMS.ComputationalEncoding

open ExecutableCandidateEnumeration ExecutableSourceEncoding.Raw
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- The incidence row of the equation tuple encoded by a base-`m` numeral. Decode the tuple
and mark each source row that occurs among its digits. -/
def frontierHeaderBits (k m code : ℕ) : List Bool :=
  let digits := ForMathlib.radixDigits m k code
  (List.range m).map fun e =>
    digits.any fun d => decide (d = e)

theorem frontierHeaderBits_computableInPolyTime (k : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => frontierHeaderBits k p.1 p.2)
      (encPair encUnary encUnary) encBits := by
  let data := encPair encUnary (encList encUnary)
  let withRow := encPair data encUnary
  let decode := (fst encUnary encUnary).prod
    (ForMathlib.computableInLogSpace_radixDigits k).computableInPolyTime
  have hbit : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × ℕ => p.1.2.any fun d => decide (d = p.2))
      withRow encBool :=
    anyWithInput (fst data encUnary).snd'
      (unary_eq' (snd withRow encUnary) (fst withRow encUnary).snd')
  exact (mapToBitsWithInput (range.comp (fst encUnary (encList encUnary)))
    (f := fun p e => p.2.any fun d => decide (d = e)) hbit).comp decode

theorem radixDigits_eq_rawTupleDecodeDirect {m k : ℕ} (code : Fin (m ^ k)) :
    ForMathlib.radixDigits m k code.val =
      List.ofFn fun i : Fin k => (rawTupleDecodeDirect code i).val := by
  rw [ForMathlib.radixDigits_eq_ofFn]
  by_cases hm : m = 0
  · have hk : k = 0 := by
      have hp : 0 < m ^ k := Nat.zero_lt_of_lt code.isLt
      by_contra hk
      simp [hm, zero_pow hk] at hp
    subst k
    rfl
  · simp [rawTupleDecodeDirect, hm]

theorem frontierHeaderBits_eq_raw {m k : ℕ} (code : Fin (m ^ k)) :
    frontierHeaderBits k m code.val =
      List.ofFn (rawHeaderBitsOfTupleDirect (rawTupleDecodeDirect code)) := by
  apply List.ext_getElem
  · simp [frontierHeaderBits]
  · intro e he he'
    simp only [frontierHeaderBits, List.getElem_map, List.getElem_range, List.getElem_ofFn,
      rawHeaderBitsOfTupleDirect, radixDigits_eq_rawTupleDecodeDirect]
    apply Bool.eq_iff_iff.mpr
    simp [List.any_eq_true, finList_mem, Fin.ext_iff]

/-- Test a predicate on every pair of distinct rows selected by a catalogue header. -/
def frontierHeaderPairs (test : SourcePayload → ℕ → ℕ → Bool)
    (p : SourcePayload) (header : List Bool) : Bool :=
  (List.range p.2.1).all fun e => (List.range p.2.1).all fun f =>
    if header.getD e false && header.getD f false then
      decide (e = f) || test p e f
    else true

theorem frontierHeaderPairs_computableInPolyTime {test : SourcePayload → ℕ → ℕ → Bool}
    (htest : ComputableInPolyTime (fun x : (SourcePayload × ℕ) × ℕ => test x.1.1 x.1.2 x.2)
      (encPair (encPair (encPair encUnary (encPair encUnary encBits)) encUnary) encUnary) encBool) :
    ComputableInPolyTime (fun x : SourcePayload × List Bool => frontierHeaderPairs test x.1 x.2)
      (encPair (encPair encUnary (encPair encUnary encBits)) encBits) encBool := by
  let source := encPair encUnary (encPair encUnary encBits)
  let input := encPair source encBits
  let row := encPair input encUnary
  have hrows := range.comp (fst source encBits).snd'.fst'
  have hx := (fst row encUnary).fst'
  have he := (fst row encUnary).snd'
  have hf := snd row encUnary
  have hheader := hx.snd'
  have hselected := bool_and' (bitsGetDWithInput hheader he false) (bitsGetDWithInput hheader hf false)
  have htest' := htest.comp ((hx.fst'.prod he).prod hf)
  have hcell : ComputableInPolyTime (fun x : ((SourcePayload × List Bool) × ℕ) × ℕ =>
      if x.1.1.2.getD x.1.2 false && x.1.1.2.getD x.2 false then
        decide (x.1.2 = x.2) || test x.1.1.1 x.1.2 x.2
      else true) (encPair row encUnary) encBool := by
    apply (hselected.ite (bool_or' (unary_eq' he hf) htest') (const true)).of_enc_eq
    intro x
    rfl
  have hrow := allWithInput (hrows.comp (fst input encUnary))
    (test := fun x f => if x.1.2.getD x.2 false && x.1.2.getD f false then
      decide (x.2 = f) || test x.1.1 x.2 f else true)
    hcell
  exact allWithInput hrows
    (test := fun x e => (List.range x.1.2.1).all fun f =>
      if x.2.getD e false && x.2.getD f false then
        decide (e = f) || test x.1 e f else true)
    (by simpa only [Function.comp_def] using hrow)

/-- Check disjointness for the distinct rows selected by the catalogue header. -/
def frontierHeaderDisjoint (p : SourcePayload) (header : List Bool) : Bool :=
  frontierHeaderPairs (fun p e f => decide (frontierSourceSharedCount p e f = 0)) p header

theorem frontierHeaderDisjoint_computableInPolyTime :
    ComputableInPolyTime (fun x : SourcePayload × List Bool => frontierHeaderDisjoint x.1 x.2)
      (encPair (encPair encUnary (encPair encUnary encBits)) encBits) encBool :=
  frontierHeaderPairs_computableInPolyTime
    (test := fun p e f => decide (frontierSourceSharedCount p e f = 0))
    (unary_eq' frontierSourceSharedCount_computableInPolyTime (const 0))

theorem frontierSourceSharedCount_zero_iff (n m : ℕ) (bits : List Bool) (e f : Fin m) :
    frontierSourceSharedCount (n, m, bits) e.val f.val = 0 ↔
      rawRowsDisjoint? (sourceTableDecode (rawSourceBitsOfList n m bits)) e f = true := by
  rw [frontierSourceSharedCount, List.countP_eq_zero, rawRowsDisjoint?]
  change _ ↔ ((finList n).all (fun i =>
    !(frontierSourceBit (n, m, bits) e.val i.val &&
      frontierSourceBit (n, m, bits) f.val i.val))) = true
  rw [← sourceRange_all n (fun i =>
    !(frontierSourceBit (n, m, bits) e.val i && frontierSourceBit (n, m, bits) f.val i))]
  simp [List.all_eq_true]
  constructor
  · intro h i hi
    cases hb : frontierSourceBit (n, m, bits) e.val i
    · exact Or.inl rfl
    · exact Or.inr (h i hi hb)
  · intro h i hi he
    exact (h i hi).resolve_left (by simp [he])

theorem frontierHeaderDisjoint_eq_raw (n m : ℕ) (bits : List Bool) (header : Fin m → Bool) :
    frontierHeaderDisjoint (n, m, bits) (List.ofFn header) =
      rawHeaderPairwiseDisjoint? (sourceTableDecode (rawSourceBitsOfList n m bits)) header := by
  apply Bool.eq_iff_iff.mpr
  simp only [frontierHeaderDisjoint, frontierHeaderPairs, rawHeaderPairwiseDisjoint?, sourceRange_all,
    rawSelectedEquationList, List.all_eq_true, List.mem_filter, finList_mem, true_and]
  have hget (e : Fin m) : (List.ofFn header).getD e.val false = header e := by
    have he : e.val < (List.ofFn header).length := by simpa using e.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he]
    simp only [List.getElem_ofFn, Option.getD_some]
  constructor
  · intro h e he f hf
    by_cases hef : e = f
    · simp [hef]
    · have hv : e.val ≠ f.val := fun hval => hef (Fin.ext hval)
      have hzero := h e trivial f trivial
      simp only [hget, he, hf, Bool.and_self, ite_true, hv, decide_false, Bool.false_or,
        decide_eq_true_eq] at hzero
      simpa [hef] using (frontierSourceSharedCount_zero_iff n m bits e f).mp hzero
  · intro h e _ f _
    simp only [hget]
    by_cases he : header e = true <;> by_cases hf : header f = true
    · by_cases hef : e = f
      · simp [hef]
      · have hv : e.val ≠ f.val := fun hval => hef (Fin.ext hval)
        have hd : rawRowsDisjoint? (sourceTableDecode (rawSourceBitsOfList n m bits)) e f = true := by
          simpa [hef] using h e he f hf
        simp [he, hf, hv, (frontierSourceSharedCount_zero_iff n m bits e f).mpr hd]
    all_goals simp [he, hf]

/-- Count equations that contain both of the given columns. -/
def frontierSourceColumnOverlap (p : SourcePayload) (i j : ℕ) : ℕ :=
  (List.range p.2.1).countP (fun e => frontierSourceBit p e i && frontierSourceBit p e j)

theorem frontierSourceColumnOverlap_computableInPolyTime :
    ComputableInPolyTime (fun x : (SourcePayload × ℕ) × ℕ =>
      frontierSourceColumnOverlap x.1.1 x.1.2 x.2)
      (encPair (encPair (encPair encUnary (encPair encUnary encBits)) encUnary) encUnary)
      encUnary := by
  let source := encPair encUnary (encPair encUnary encBits)
  let column := encPair source encUnary
  let columns := encPair column encUnary
  have hx := fst columns encUnary
  have he := snd columns encUnary
  have hp := (fst column encUnary).fst'
  have hi := (fst column encUnary).snd'
  have hj := snd column encUnary
  have hrows := range.comp ((fst encUnary encBits).comp hp.snd')
  have hbit₁ := frontierSourceBit_computableInPolyTime.comp (((hp.comp hx).prod he).prod (hi.comp hx))
  have hbit₂ := frontierSourceBit_computableInPolyTime.comp (((hp.comp hx).prod he).prod (hj.comp hx))
  exact countPWithInput hrows
    (test := fun x e => frontierSourceBit x.1.1 e x.1.2 && frontierSourceBit x.1.1 e x.2)
    (by simpa only [Function.comp_def] using bool_and' hbit₁ hbit₂)

theorem frontierSourceColumnOverlap_zero_iff (n m : ℕ) (bits : List Bool) (i j : Fin n) :
    frontierSourceColumnOverlap (n, m, bits) i.val j.val = 0 ↔
      ∀ e : Fin m, ¬(sourceVarBit (rawSourceBitsOfList n m bits) e i &&
        sourceVarBit (rawSourceBitsOfList n m bits) e j) = true := by
  rw [frontierSourceColumnOverlap, List.countP_eq_zero]
  constructor
  · intro h e
    exact h e.val (List.mem_range.mpr e.isLt)
  · intro h e he
    exact h ⟨e, List.mem_range.mp he⟩

/-- Two selected equations pass the second legitimacy condition when no equation contains a
variable from each of their supports. -/
def frontierRowsLegitB (p : SourcePayload) (e f : ℕ) : Bool :=
  (List.range p.1).all fun i => (List.range p.1).all fun j =>
    if frontierSourceBit p e i && frontierSourceBit p f j then
      decide (frontierSourceColumnOverlap p i j = 0)
    else true

theorem frontierRowsLegitB_computableInPolyTime :
    ComputableInPolyTime (fun x : (SourcePayload × ℕ) × ℕ => frontierRowsLegitB x.1.1 x.1.2 x.2)
      (encPair (encPair (encPair encUnary (encPair encUnary encBits)) encUnary) encUnary)
      encBool := by
  let source := encPair encUnary (encPair encUnary encBits)
  let rows := encPair (encPair source encUnary) encUnary
  let first := encPair rows encUnary
  have hcols := range.comp (fst (encPair source encUnary) encUnary).fst'.fst'
  have hr := (fst first encUnary).fst'
  have hi := (fst first encUnary).snd'
  have hj := snd first encUnary
  have hp := hr.fst'.fst'
  have hb₁ := frontierSourceBit_computableInPolyTime.comp ((hp.prod hr.fst'.snd').prod hi)
  have hb₂ := frontierSourceBit_computableInPolyTime.comp ((hp.prod hr.snd').prod hj)
  have hc := frontierSourceColumnOverlap_computableInPolyTime.comp ((hp.prod hi).prod hj)
  have hcell : ComputableInPolyTime
      (fun x : (((SourcePayload × ℕ) × ℕ) × ℕ) × ℕ =>
        if frontierSourceBit x.1.1.1.1 x.1.1.1.2 x.1.2 &&
            frontierSourceBit x.1.1.1.1 x.1.1.2 x.2 then
          decide (frontierSourceColumnOverlap x.1.1.1.1 x.1.2 x.2 = 0)
        else true) (encPair first encUnary) encBool :=
    (bool_and' hb₁ hb₂).ite (unary_eq' hc (const 0)) (const true)
  have hinner := allWithInput (hcols.comp (fst rows encUnary))
    (test := fun x j => if frontierSourceBit x.1.1.1 x.1.1.2 x.2 &&
        frontierSourceBit x.1.1.1 x.1.2 j then
      decide (frontierSourceColumnOverlap x.1.1.1 x.2 j = 0) else true) hcell
  exact allWithInput hcols
    (test := fun x i => (List.range x.1.1.1).all fun j =>
      if frontierSourceBit x.1.1 x.1.2 i && frontierSourceBit x.1.1 x.2 j then
        decide (frontierSourceColumnOverlap x.1.1 i j = 0) else true)
    (by simpa only [Function.comp_def] using hinner)

/-- Test the three catalogue header conditions on the input's declared source rows. -/
def frontierLegitimateHeader (k : ℕ) (p : SourcePayload) (header : List Bool) : Bool :=
  decide ((List.range p.2.1).countP (fun e => header.getD e false) = k) &&
    frontierHeaderDisjoint p header && frontierHeaderPairs frontierRowsLegitB p header

theorem frontierLegitimateHeader_computableInPolyTime (k : ℕ) :
    ComputableInPolyTime (fun x : SourcePayload × List Bool => frontierLegitimateHeader k x.1 x.2)
      (encPair (encPair encUnary (encPair encUnary encBits)) encBits) encBool := by
  let source := encPair encUnary (encPair encUnary encBits)
  let input := encPair source encBits
  have hrows := range.comp (fst source encBits).snd'.fst'
  have hbit := bitsGetDWithInput ((snd source encBits).comp (fst input encUnary)) (snd input encUnary) false
  have hcount := countPWithInput hrows (test := fun x e => x.2.getD e false)
    (by simpa only [Function.comp_def] using hbit)
  exact bool_and' (bool_and' (unary_eq' hcount (const k)) frontierHeaderDisjoint_computableInPolyTime)
    (frontierHeaderPairs_computableInPolyTime (test := frontierRowsLegitB) frontierRowsLegitB_computableInPolyTime)

theorem frontierRowsLegitB_eq_raw (n m : ℕ) (bits : List Bool) (e f : Fin m) :
    frontierRowsLegitB (n, m, bits) e.val f.val =
      rawRowsLegitB? (sourceTableDecode (rawSourceBitsOfList n m bits)) e f := by
  apply Bool.eq_iff_iff.mpr
  simp only [frontierRowsLegitB, rawRowsLegitB?, sourceRange_all, List.all_eq_true,
    finList_mem, true_implies]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  change (if frontierSourceBit (n, m, bits) e.val i.val &&
      frontierSourceBit (n, m, bits) f.val j.val then _ else true) = true ↔
    (if frontierSourceBit (n, m, bits) e.val i.val &&
      frontierSourceBit (n, m, bits) f.val j.val then _ else true) = true
  split
  · rw [decide_eq_true_eq, frontierSourceColumnOverlap_zero_iff]
    simp [List.all_eq_true, finList_mem, sourceTableDecode, Bool.not_eq_true]
    constructor
    · intro h row
      cases hb : sourceVarBit (rawSourceBitsOfList n m bits) row i
      · exact Or.inl rfl
      · exact Or.inr (h row hb)
    · intro h row hb
      exact (h row).resolve_left (by simp [hb])
  · simp

theorem frontierLegitimateHeader_eq_raw (k n m : ℕ) (bits : List Bool) (header : Fin m → Bool) :
    frontierLegitimateHeader k (n, m, bits) (List.ofFn header) =
      rawLegitimateHeader? (sourceTableDecode (rawSourceBitsOfList n m bits)) k header := by
  have hget (e : Fin m) : (List.ofFn header).getD e.val false = header e := by
    have he : e.val < (List.ofFn header).length := by simp
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he]
    simp only [List.getElem_ofFn, Option.getD_some]
  have hcard : decide ((List.range m).countP (fun e => (List.ofFn header).getD e false) = k) =
      rawHeaderCardValid? k header := by
    rw [sourceRange_countP]
    apply Bool.eq_iff_iff.mpr
    simp [rawHeaderCardValid?, rawSelectedEquationList]
  have hpair : frontierHeaderPairs frontierRowsLegitB (n, m, bits) (List.ofFn header) =
      rawHeaderLegitB? (sourceTableDecode (rawSourceBitsOfList n m bits)) header := by
    apply Bool.eq_iff_iff.mpr
    simp only [frontierHeaderPairs, rawHeaderLegitB?, sourceRange_all, rawSelectedEquationList,
      List.all_eq_true, List.mem_filter, finList_mem, true_and, hget, frontierRowsLegitB_eq_raw]
    constructor
    · intro h e he f hf
      have hh := h e trivial f trivial
      by_cases hef : e = f
      · simp [hef]
      · have hv : e.val ≠ f.val := fun eq => hef (Fin.ext eq)
        simpa [he, hf, hef, hv] using hh
    · intro h e _ f _
      by_cases he : header e = true <;> by_cases hf : header f = true
      · by_cases hef : e = f
        · simp [hef]
        · have hv : e.val ≠ f.val := fun eq => hef (Fin.ext eq)
          simpa [he, hf, hef, hv] using h e he f hf
      all_goals simp [he, hf]
  unfold frontierLegitimateHeader rawLegitimateHeader?
  rw [hcard, frontierHeaderDisjoint_eq_raw, hpair]

/-- Enumerate the legitimate encoded headers in the raw catalogue's descending tuple-code order. -/
def frontierLegitimateHeaders (k : ℕ) (p : SourcePayload) : List (List Bool) :=
  ((List.range (p.2.1 ^ k)).reverse.map (frontierHeaderBits k p.2.1)).filter
    (frontierLegitimateHeader k p)

theorem frontierLegitimateHeaders_computableInPolyTime (k : ℕ) :
    ComputableInPolyTime (frontierLegitimateHeaders k)
      (encPair encUnary (encPair encUnary encBits)) (encList encBits) := by
  let source := encPair encUnary (encPair encUnary encBits)
  have hm := (snd encUnary (encPair encUnary encBits)).fst'
  have hn := (unary_pow k).comp hm
  have hp := fst source encUnary
  have hj := snd source encUnary
  have hreverse := unary_sub' (unary_sub' (hn.comp hp) (const 1)) hj
  have hheader := (frontierHeaderBits_computableInPolyTime k).comp ((hm.comp hp).prod hreverse)
  have hlist := mapWithInput (range.comp hn)
    (f := fun p j => frontierHeaderBits k p.2.1 (p.2.1 ^ k - 1 - j))
    (by simpa only [Function.comp_def] using hheader)
  apply (filterWithInput hlist (frontierLegitimateHeader_computableInPolyTime k)).of_enc_eq
  intro p
  simp only [frontierLegitimateHeaders, List.range_eq_range', List.reverse_range', Nat.zero_add,
    List.map_map, Function.comp_def]

theorem frontierLegitimateHeaders_eq_raw (k n m : ℕ) (bits : List Bool) :
    frontierLegitimateHeaders k (n, m, bits) =
      (rawLegitimateHeaderCodesDirect (sourceTableDecode (rawSourceBitsOfList n m bits)) k).map
        List.ofFn := by
  unfold frontierLegitimateHeaders rawLegitimateHeaderCodesDirect
  change (((List.range (m ^ k)).reverse.map (frontierHeaderBits k m)).filter
    (frontierLegitimateHeader k (n, m, bits))) = _
  rw [← sourceFinList_map_val, List.map_map]
  have hencode : frontierHeaderBits k m ∘ (Fin.val : Fin (m ^ k) → ℕ) =
      fun i => List.ofFn (rawHeaderBitsOfTupleDirect (rawTupleDecodeDirect i)) := by
    funext i
    exact frontierHeaderBits_eq_raw i
  rw [hencode, List.filter_map, List.map_map]
  simp only [Function.comp_def, frontierLegitimateHeader_eq_raw]

end UniqueGames.KMS.ComputationalEncoding
