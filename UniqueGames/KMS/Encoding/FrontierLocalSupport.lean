import UniqueGames.KMS.Encoding.FrontierHeaders
import UniqueGames.KMS.Encoding.FrontierRowReduction

namespace UniqueGames.KMS.ComputationalEncoding

open ExecutableCandidateEnumeration ExecutableSourceEncoding.Raw
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- The coordinates covered by the selected equations, in increasing order. -/
def frontierLocalSupport (p : SourcePayload) (header : List Bool) : List ℕ :=
  (List.range p.1).filter fun i =>
    (List.range p.2.1).any fun e => header.getD e false && frontierSourceBit p e i

theorem frontierLocalSupport_computableInPolyTime :
    ComputableInPolyTime (fun x : SourcePayload × List Bool => frontierLocalSupport x.1 x.2)
      (encPair (encPair encUnary (encPair encUnary encBits)) encBits) (encList encUnary) := by
  let source := encPair encUnary (encPair encUnary encBits)
  let input := encPair source encBits
  let column := encPair input encUnary
  have hcols := range.comp (fst source encBits).fst'
  have hrows := range.comp (((fst source encBits).comp (fst input encUnary)).snd'.fst')
  have hx := (fst column encUnary).fst'
  have he := snd column encUnary
  have hi := (fst column encUnary).snd'
  have hselected := bitsGetDWithInput hx.snd' he false
  have hbit := frontierSourceBit_computableInPolyTime.comp ((hx.fst'.prod he).prod hi)
  have htest := anyWithInput hrows
    (test := fun x e => x.1.2.getD e false && frontierSourceBit x.1.1 e x.2)
    (by simpa only [Function.comp_def] using bool_and' hselected hbit)
  exact filterWithInput hcols
    (test := fun x i => (List.range x.1.2.1).any fun e =>
      x.2.getD e false && frontierSourceBit x.1 e i)
    (by simpa only [Function.comp_def] using htest)

theorem frontierLocalSupport_eq_raw (n m : ℕ) (bits : List Bool) (header : Fin m → Bool) :
    frontierLocalSupport (n, m, bits) (List.ofFn header) =
      (rawLocalSupportList (sourceTableDecode (rawSourceBitsOfList n m bits)) header).map Fin.val := by
  have hcols : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem <;> simp
  unfold frontierLocalSupport rawLocalSupportList
  change (List.range n).filter _ = _
  rw [← hcols, List.filter_map]
  congr 1
  apply List.filter_congr
  intro i _
  apply Bool.eq_iff_iff.mpr
  rw [rawLocalSupportMember?_iff]
  simp only [Function.comp_def, List.any_eq_true, List.mem_range, Bool.and_eq_true]
  have hget (e : Fin m) : (List.ofFn header).getD e.val false = header e := by
    have he : e.val < (List.ofFn header).length := by simp
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he]
    simp only [List.getElem_ofFn, Option.getD_some]
  constructor
  · rintro ⟨e, he, hselected, hb⟩
    exact ⟨⟨e, he⟩, (hget ⟨e, he⟩).symm ▸ hselected, hb⟩
  · rintro ⟨e, hselected, hb⟩
    exact ⟨e.val, e.isLt, hget e ▸ hselected, hb⟩

/-- Embed a local vector numeral at the coordinates of the selected support. -/
def frontierLocalAmbientRow (k n : ℕ) (support : List ℕ) (code : ℕ) : List Bool :=
  (List.range n).map fun i =>
    let idx := support.idxOf i
    decide (idx < support.length) && decide (idx < 3 * k) && code.testBit idx

theorem frontierLocalAmbientRow_computableInPolyTime (k : ℕ) :
    ComputableInPolyTime (fun x : ℕ × List ℕ × ℕ => frontierLocalAmbientRow k x.1 x.2.1 x.2.2)
      (encPair encUnary (encPair (encList encUnary) encUnary)) encBits := by
  let rest := encPair (encList encUnary) encUnary
  let input := encPair encUnary rest
  have hx := fst input encUnary
  have hi := snd input encUnary
  have hs := hx.snd'.fst'
  have hc := hx.snd'.snd'
  have hidx := idxOfWithInput hs hi
  have hvalid := bool_and' (unary_lt' hidx ((length_list encUnary).comp hs))
    (unary_lt' hidx (const (3 * k)))
  apply (mapToBitsWithInput (range.comp (fst encUnary rest))
    (f := fun x i => decide (x.2.1.idxOf i < x.2.1.length) &&
      decide (x.2.1.idxOf i < 3 * k) && x.2.2.testBit (x.2.1.idxOf i))
    (by simpa only [Function.comp_def] using bool_and' hvalid (unary_testBit' hc hidx))).of_enc_eq
  intro x
  rfl

theorem sourceIdxOf_map_val {n : ℕ} (i : Fin n) (support : List (Fin n)) :
    (support.map Fin.val).idxOf i.val = support.idxOf i := by
  induction support with
  | nil => rfl
  | cons j support ih =>
    by_cases h : i = j
    · subst j
      simp
    · have hv : i.val ≠ j.val := fun he => h (Fin.ext he)
      simp [List.idxOf_cons, h, hv, ih, Ne.symm h, Ne.symm hv]

theorem frontierLocalAmbientRow_eq_raw (n m k : ℕ) (bits : List Bool)
    (header : Fin m → Bool) (code : Fin (2 ^ (3 * k))) :
    frontierLocalAmbientRow k n (frontierLocalSupport (n, m, bits) (List.ofFn header)) code.val =
      List.ofFn (rawLocalVectorToAmbientDirect
        (sourceTableDecode (rawSourceBitsOfList n m bits)) header (rawLocalBoolVectorDecode _ code)) := by
  rw [frontierLocalSupport_eq_raw]
  apply List.ext_getElem
  · simp [frontierLocalAmbientRow]
  · intro j hj hj'
    let i : Fin n := ⟨j, by simpa using hj'⟩
    let T := sourceTableDecode (rawSourceBitsOfList n m bits)
    let support := rawLocalSupportList T header
    simp only [frontierLocalAmbientRow, List.getElem_map, List.getElem_range, List.getElem_ofFn,
      List.length_map]
    change (decide ((support.map Fin.val).idxOf i.val < support.length) &&
      decide ((support.map Fin.val).idxOf i.val < 3 * k) &&
      code.val.testBit ((support.map Fin.val).idxOf i.val)) =
      rawLocalVectorToAmbientDirect T header (rawLocalBoolVectorDecode _ code) i
    rw [sourceIdxOf_map_val, rawLocalVectorToAmbientDirect]
    have hmem : support.idxOf i < support.length ↔ rawLocalSupportMember? T header i = true := by
      rw [List.idxOf_lt_length_iff]
      simp [support, rawLocalSupportList]
    by_cases h : rawLocalSupportMember? T header i = true <;>
      by_cases hidx : support.idxOf i < 3 * k <;>
      simp [hmem, h, hidx, support, rawLocalBoolVectorDecode]

/-- Emit the ambient rows selected by the local characteristic table. -/
def frontierLocalAmbientRows (k n : ℕ) (support : List ℕ) (localBits : List Bool) :
    List (List Bool) :=
  (((List.range (2 ^ (3 * k))).reverse).filter fun i => localBits.getD i false).map
    (frontierLocalAmbientRow k n support)

theorem frontierLocalAmbientRows_computableInPolyTime (k : ℕ) :
    ComputableInPolyTime
      (fun x : ℕ × List ℕ × List Bool => frontierLocalAmbientRows k x.1 x.2.1 x.2.2)
      (encPair encUnary (encPair (encList encUnary) encBits)) (encList encBits) := by
  let rest := encPair (encList encUnary) encBits
  let input := encPair encUnary rest
  have hx := fst input encUnary
  have hi := snd input encUnary
  have hbit := bitsGetDWithInput hx.snd'.snd' hi false
  have hcodes := filterWithInput
    (const (encIn := input) (encOut := encList encUnary) ((List.range (2 ^ (3 * k))).reverse))
    (test := fun x i => x.2.2.getD i false)
    (by simpa only [Function.comp_def] using hbit)
  have hrow := (frontierLocalAmbientRow_computableInPolyTime k).comp
    (hx.fst'.prod (hx.snd'.fst'.prod hi))
  exact mapWithInput hcodes
    (f := fun x i => frontierLocalAmbientRow k x.1 x.2.1 i)
    (by simpa only [Function.comp_def] using hrow)

theorem frontierLocalAmbientRows_eq_raw (n m k : ℕ) (bits : List Bool)
    (header : Fin m → Bool) (localBits : Fin (2 ^ (3 * k)) → Bool) :
    frontierLocalAmbientRows k n (frontierLocalSupport (n, m, bits) (List.ofFn header))
        (List.ofFn localBits) =
      (rawLocalAmbientGeneratorRowsDirect (sourceTableDecode (rawSourceBitsOfList n m bits))
        header localBits).map List.ofFn := by
  have hget (i : Fin (2 ^ (3 * k))) : (List.ofFn localBits).getD i.val false = localBits i := by
    have hi : i.val < (List.ofFn localBits).length := by simp
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    simp only [List.getElem_ofFn, Option.getD_some]
  unfold frontierLocalAmbientRows rawLocalAmbientGeneratorRowsDirect
  rw [← sourceFinList_map_val, List.filter_map, List.map_map, List.map_map]
  simp only [Function.comp_def, hget, frontierLocalAmbientRow_eq_raw]

/-- Emit the selected equation incidence rows in descending source order. -/
def frontierEquationRows (p : SourcePayload) (header : List Bool) : List (List Bool) :=
  (((List.range p.2.1).reverse).filter fun e => header.getD e false).map fun e =>
    (List.range p.1).map (frontierSourceBit p e)

theorem frontierEquationRows_computableInPolyTime :
    ComputableInPolyTime (fun x : SourcePayload × List Bool => frontierEquationRows x.1 x.2)
      (encPair (encPair encUnary (encPair encUnary encBits)) encBits) (encList encBits) := by
  let source := encPair encUnary (encPair encUnary encBits)
  let input := encPair source encBits
  let row := encPair input encUnary
  have hx := fst input encUnary
  have he := snd input encUnary
  have hm := (fst source encBits).snd'.fst'
  have hindices := mapWithInput (range.comp hm)
    (f := fun x j => x.1.2.1 - 1 - j)
    (unary_sub' (unary_sub' (hm.comp hx) (const 1)) he)
  have hselected := filterWithInput hindices (test := fun x e => x.2.getD e false)
    (bitsGetDWithInput hx.snd' he false)
  have hcols := range.comp hx.fst'.fst'
  have hr := fst row encUnary
  have hb := frontierSourceBit_computableInPolyTime.comp
    (((hr.fst'.fst').prod hr.snd').prod (snd row encUnary))
  have hrows := mapToBitsWithInput hcols (f := fun x i => frontierSourceBit x.1.1 x.2 i)
    (by simpa only [Function.comp_def] using hb)
  apply (mapWithInput hselected (f := fun x e => (List.range x.1.1).map (frontierSourceBit x.1 e))
    (by simpa only [Function.comp_def] using hrows)).of_enc_eq
  intro x
  simp only [frontierEquationRows, List.range_eq_range', List.reverse_range', Nat.zero_add,
    Function.comp_def]

open ExecutableRowReduction in
theorem frontierEquationRows_eq_raw (n m : ℕ) (bits : List Bool) (header : Fin m → Bool) :
    frontierEquationRows (n, m, bits) (List.ofFn header) =
      (rawEquationGeneratorRows (sourceTableDecode (rawSourceBitsOfList n m bits)) header).map
        List.ofFn := by
  have hget (e : Fin m) : (List.ofFn header).getD e.val false = header e := by
    have he : e.val < (List.ofFn header).length := by simp
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he]
    simp only [List.getElem_ofFn, Option.getD_some]
  unfold frontierEquationRows rawEquationGeneratorRows
  change (((List.range m).reverse).filter _).map _ = _
  rw [← sourceFinList_map_val, List.filter_map, List.map_map, List.map_map]
  simp only [Function.comp_def, hget]
  apply List.map_congr_left
  intro e _
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rfl

/-- Check the support size, local dimension and containment of the selected equations. -/
def frontierLocalSpanValid (ell k : ℕ) (p : SourcePayload) (header localBits : List Bool) : Bool :=
  let support := frontierLocalSupport p header
  let rows := frontierLocalAmbientRows k p.1 support localBits
  decide (support.length = 3 * k) && decide (frontierPivotRank rows = ell + k) &&
    decide (frontierPivotRank rows = frontierPivotRank (rows ++ frontierEquationRows p header))

theorem frontierLocalSpanValid_computableInPolyTime (ell k : ℕ) :
    ComputableInPolyTime
      (fun x : (SourcePayload × List Bool) × List Bool =>
        frontierLocalSpanValid ell k x.1.1 x.1.2 x.2)
      (encPair (encPair (encPair encUnary (encPair encUnary encBits)) encBits) encBits) encBool := by
  let source := encPair encUnary (encPair encUnary encBits)
  let ctx := encPair source encBits
  have hx := fst ctx encBits
  have hs := frontierLocalSupport_computableInPolyTime.comp hx
  have hr := (frontierLocalAmbientRows_computableInPolyTime k).comp
    (hx.fst'.fst'.prod (hs.prod (snd ctx encBits)))
  have he := frontierEquationRows_computableInPolyTime.comp hx
  have rank := frontierPivotRank_computableInPolyTime
  have ha := rank.comp hr
  have hb := rank.comp (listAppend' hr he)
  exact bool_and' (bool_and' (unary_eq' ((length_list encUnary).comp hs) (const (3 * k)))
    (unary_eq' ha (const (ell + k)))) (unary_eq' ha hb)

theorem frontierLocalSpanValid_eq_raw (ell k n m : ℕ) (bits : List Bool)
    (header : Fin m → Bool) (localBits : Fin (2 ^ (3 * k)) → Bool) :
    frontierLocalSpanValid ell k (n, m, bits) (List.ofFn header) (List.ofFn localBits) =
      rawLocalBlockSpanValidDirect? (ell := ell) (k := k)
        (sourceTableDecode (rawSourceBitsOfList n m bits)) header localBits := by
  dsimp only [frontierLocalSpanValid, Prod.fst]
  rw [frontierLocalAmbientRows_eq_raw, frontierEquationRows_eq_raw, ← List.map_append]
  simp only [frontierPivotRank_eq, frontierLocalSupport_eq_raw, List.length_map, rawLocalBlockSpanValidDirect?]
  split <;> simp_all

end UniqueGames.KMS.ComputationalEncoding
