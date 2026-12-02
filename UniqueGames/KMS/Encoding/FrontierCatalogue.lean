import UniqueGames.KMS.Encoding.FrontierLocalSupport
import UniqueGames.KMS.ExplicitGame.CatalogueData
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

namespace UniqueGames.KMS.ComputationalEncoding

open ExecutableCandidateEnumeration ExecutableSourceEncoding.Raw
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- Enumerate the encoded generating presentations, preserving the raw catalogue's order. -/
def frontierCandidateCodes (ell k : ℕ) (p : SourcePayload) : List (List Bool × List Bool) :=
  (frontierLegitimateHeaders k p).flatMap fun header =>
    ((rawLocalCharacteristicTableCodesDirect k).map List.ofFn
      |>.filter (frontierLocalSpanValid ell k p header)).map fun localBits => (header, localBits)

attribute [local irreducible] rawLocalCharacteristicTableCodesDirect frontierLocalSpanValid
  frontierLegitimateHeaders in
theorem frontierCandidateCodes_computableInPolyTime (ell k : ℕ) :
    ComputableInPolyTime (frontierCandidateCodes ell k)
      (encPair encUnary (encPair encUnary encBits)) (encList (encPair encBits encBits)) := by
  let source := encPair encUnary (encPair encUnary encBits)
  let ctx := encPair source encBits
  have hl := filterWithInput
    (const (encIn := ctx) (encOut := encList encBits) ((rawLocalCharacteristicTableCodesDirect k).map List.ofFn))
    (test := fun x bits => frontierLocalSpanValid ell k x.1 x.2 bits)
    (frontierLocalSpanValid_computableInPolyTime ell k)
  have pair := ((fst ctx encBits).snd'.prod (snd ctx encBits))
  have hcode := mapWithInput hl (f := fun x bits => (x.2, bits)) pair
  exact flatMapWithInput (frontierLegitimateHeaders_computableInPolyTime k)
    (f := fun p header => ((rawLocalCharacteristicTableCodesDirect k).map List.ofFn
      |>.filter (frontierLocalSpanValid ell k p header)).map fun bits => (header, bits)) hcode

theorem frontierCandidateCodes_eq_raw (ell k n m : ℕ) (bits : List Bool) :
    frontierCandidateCodes ell k (n, m, bits) =
      (rawCandidateCodes (ell := ell) (k := k) (sourceTableDecode (rawSourceBitsOfList n m bits))).map
        (fun p => (List.ofFn p.1, List.ofFn p.2)) := by
  unfold frontierCandidateCodes rawCandidateCodes
  rw [frontierLegitimateHeaders_eq_raw, List.flatMap_map, List.map_flatMap]
  apply List.flatMap_congr
  intro header _
  simp only [Function.comp_def, List.filter_map, List.map_map, frontierLocalSpanValid_eq_raw]

open ExecutableRowReduction in
/-- Normalize a fixed-width characteristic table by looking up its span closure. -/
def frontierNormalizeLocalCode (k : ℕ) (bits : List Bool) : List Bool :=
  (rawLocalCharacteristicTableCodesDirect k).foldr (fun code next =>
    if List.ofFn code = bits then
      List.ofFn (rowSpanCharacteristicBits (rawLocalSubspaceGeneratorRowsDirect k code))
    else next) []

open ExecutableRowReduction in
attribute [local irreducible] rawLocalCharacteristicTableCodesDirect rowSpanCharacteristicBits
    rawLocalSubspaceGeneratorRowsDirect in
theorem frontierNormalizeLocalCode_computableInPolyTime (k : ℕ) :
    ComputableInPolyTime (frontierNormalizeLocalCode k) encBits encBits := by
  have hfold (codes : List (LocalSubspaceBitString k)) :
      ComputableInPolyTime (fun bits => codes.foldr (fun code next =>
        if List.ofFn code = bits then
          List.ofFn (rowSpanCharacteristicBits (rawLocalSubspaceGeneratorRowsDirect k code))
        else next) []) encBits encBits := by
    induction codes with
    | nil => exact const []
    | cons code codes ih =>
      apply ((decide_eq' (const (List.ofFn code)) (id' (encIn := encBits))).ite
        (const (List.ofFn (rowSpanCharacteristicBits (rawLocalSubspaceGeneratorRowsDirect k code)))) ih).of_enc_eq
      intro bits
      simp only [List.foldr_cons, decide_eq_true_eq, id_eq]
  exact hfold (rawLocalCharacteristicTableCodesDirect k)

open ExecutableRowReduction in
theorem frontierNormalizeLocalCode_eq (k : ℕ) (code : LocalSubspaceBitString k) :
    frontierNormalizeLocalCode k (List.ofFn code) =
      List.ofFn (rowSpanCharacteristicBits (rawLocalSubspaceGeneratorRowsDirect k code)) := by
  have hmem : code ∈ rawLocalCharacteristicTableCodesDirect k := by
    rw [rawLocalCharacteristicTableCodesDirect_eq_raw, ← List.mem_toFinset,
      rawLocalCharacteristicTableCodes_toFinset]
    exact Finset.mem_univ _
  unfold frontierNormalizeLocalCode
  revert hmem
  induction rawLocalCharacteristicTableCodesDirect k with
  | nil => simp
  | cons head tail ih =>
    intro hmem
    by_cases he : head = code
    · subst head
      simp
    · have hne : List.ofFn head ≠ List.ofFn code := fun h => he (List.ofFn_injective h)
      simp only [List.foldr_cons, ite_eq_right hne]
      exact ih ((List.mem_cons.mp hmem).resolve_left (Ne.symm he))

/-- Normalize every candidate while preserving the source header and enumeration order. -/
def frontierNormalizedCandidates (ell k : ℕ) (p : SourcePayload) : List (List Bool × List Bool) :=
  (frontierCandidateCodes ell k p).map fun code => (code.1, frontierNormalizeLocalCode k code.2)

attribute [local irreducible] frontierCandidateCodes frontierNormalizeLocalCode in
theorem frontierNormalizedCandidates_computableInPolyTime (ell k : ℕ) :
    ComputableInPolyTime (frontierNormalizedCandidates ell k)
      (encPair encUnary (encPair encUnary encBits)) (encList (encPair encBits encBits)) := by
  let source := encPair encUnary (encPair encUnary encBits)
  let code := encPair encBits encBits
  have hx := snd source code
  have hnorm := (frontierNormalizeLocalCode_computableInPolyTime k).comp hx.snd'
  exact mapWithInput (frontierCandidateCodes_computableInPolyTime ell k)
    (f := fun _ p => (p.1, frontierNormalizeLocalCode k p.2))
    (by simpa only [Function.comp_def] using hx.fst'.prod hnorm)

theorem frontierNormalizedCandidates_eq_raw (ell k n m : ℕ) (bits : List Bool) :
    frontierNormalizedCandidates ell k (n, m, bits) =
      (rawCandidateCanonicalCodeDataList (ell := ell) (k := k)
        (sourceTableDecode (rawSourceBitsOfList n m bits))).map
        (fun p => (List.ofFn p.1, List.ofFn p.2)) := by
  unfold frontierNormalizedCandidates rawCandidateCanonicalCodeDataList
  rw [frontierCandidateCodes_eq_raw, List.map_map, List.map_map]
  simp only [Function.comp_def, rawCandidateCanonicalCodeData, frontierNormalizeLocalCode_eq]

theorem frontierDedup_computableInPolyTime {α : Type} [DecidableEq α]
    (enc : α ↪ List Bool) (fallback : α) :
    ComputableInPolyTime (List.dedup : List α → List α) (encList enc) (encList enc) := by
  let input := encList enc
  have hlen := length_list enc
  have hs := fst input encUnary
  have hi := snd input encUnary
  have hget := listGetDWithInput hs (unary_sub' (unary_sub' (hlen.comp hs) (const 1)) hi) fallback
  have hrev : ComputableInPolyTime (List.reverse : List α → List α) input input := by
    apply (mapWithInput (range.comp hlen)
      (f := fun l i => l.getD (l.length - 1 - i) fallback)
      (by simpa only [Function.comp_def] using hget)).of_enc_eq
    intro l
    congr 1
    apply List.ext_getElem
    · simp
    · intro i hl hr
      simp only [Function.comp_def, List.getElem_map, List.getElem_range, List.getElem_reverse,
        List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_getElem (by simp at hl; omega)]
      rfl
  let step := fun (acc : List α) (a : α) => if a ∈ acc then acc else a :: acc
  have ha := snd input enc
  have hacc := fst input enc
  have hc := anyWithInput hacc (test := fun x b => decide (x.2 = b))
    (decide_eq' (ha.comp (fst (encPair input enc) enc)) (snd (encPair input enc) enc))
  have hstep : ComputableInPolyTime (fun x : List α × α => step x.1 x.2)
      (encPair input enc) input := by
    apply (hc.ite hacc ((cons enc).comp (ha.prod hacc))).of_enc_eq
    intro x
    simp only [step, Function.comp_def, List.any_eq_true, decide_eq_true_eq]
    simp
  have hfull := hstep.comp ((fst (encPair input input) enc).snd'.prod (snd (encPair input input) enc))
  have hfold : ComputableInPolyTime (fun l : List α => l.reverse.foldl step []) input input := by
    apply foldlWith_of_bounded_growth (par := id) (step := fun _ => step)
      (id' (encIn := input)) hrev (const [])
      (by simpa only [Function.comp_def] using hfull)
      (growth := fun l => 2 * (input l).length + 1)
    · exact PolyBounded.of_forall_le 2 1 (by intro l; simp)
    · intro l acc a ha
      have hsize := SizedListEncoding.length_elem_le (encA := enc) (encL := input)
        l a (by simpa using ha)
      dsimp only [step]
      split
      · omega
      · simp only [input, encList_cons, List.length_append, length_frame]
        change (enc a).length ≤ (encList enc l).length at hsize
        omega
  apply hfold.of_enc_eq
  intro l
  rw [List.foldl_reverse]
  congr 1
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp [step, List.dedup_cons, ← ih]

/-- The normalized vertex catalogue with only the last occurrence of each code retained. -/
def frontierCatalogue (ell k : ℕ) (p : SourcePayload) : List (List Bool × List Bool) :=
  (frontierNormalizedCandidates ell k p).dedup

theorem frontierCatalogue_computableInPolyTime (ell k : ℕ) :
    ComputableInPolyTime (frontierCatalogue ell k)
      (encPair encUnary (encPair encUnary encBits)) (encList (encPair encBits encBits)) :=
  (frontierDedup_computableInPolyTime (encPair encBits encBits) ([], [])).comp
    (frontierNormalizedCandidates_computableInPolyTime ell k)

theorem frontierCatalogue_eq_raw (ell k n m : ℕ) (bits : List Bool) :
    frontierCatalogue ell k (n, m, bits) =
      (rawCandidateCanonicalCodeDataCatalogue (ell := ell) (k := k)
        (sourceTableDecode (rawSourceBitsOfList n m bits))).map
        (fun p => (List.ofFn p.1, List.ofFn p.2)) := by
  unfold frontierCatalogue rawCandidateCanonicalCodeDataCatalogue
  rw [frontierNormalizedCandidates_eq_raw]
  let encode : RawCanonicalCode m k → List Bool × List Bool := fun p => (List.ofFn p.1, List.ofFn p.2)
  have hinj : Function.Injective encode := by
    intro a b h
    exact Prod.ext (List.ofFn_injective (congrArg Prod.fst h))
      (List.ofFn_injective (congrArg Prod.snd h))
  generalize rawCandidateCanonicalCodeDataList (ell := ell) (k := k)
    (sourceTableDecode (rawSourceBitsOfList n m bits)) = codes
  change (codes.map encode).dedup = codes.dedup.map encode
  induction codes with
  | nil => rfl
  | cons a as ih =>
    have hmem : encode a ∈ as.map encode ↔ a ∈ as := by
      simp [List.mem_map, hinj.eq_iff]
    by_cases ha : a ∈ as <;> simp [List.dedup_cons, hmem, ih, ha]

end UniqueGames.KMS.ComputationalEncoding
