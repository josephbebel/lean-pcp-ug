import UniqueGames.DKKMS.ThreeLinEncoding
import UniqueGames.DKKMS.MainResult.Degenerate
import UniqueGames.DKKMS.TheoremB.FoldedEnumerate
import CslibFrontier.Foundations.Data.BitString.ZModSpace

namespace UniqueGames.DKKMS.TheoremB

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open scoped BigOperators

open Cslib.BitString in
theorem xorSelected_eq_fieldSum {ell n : ℕ} (c : Fin ell → ZMod 2)
    (basis : Fin ell → Fin n → ZMod 2) :
    listXorSelected n (List.ofFn ((toZModSpace (Fin ell)).symm c))
        (List.ofFn fun i => List.ofFn ((toZModSpace (Fin n)).symm (basis i))) =
      List.ofFn ((toZModSpace (Fin n)).symm (∑ i, c i • basis i)) := by
  rw [listXorSelected_eq_ofFn_sum, map_sum]
  apply congrArg List.ofFn
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smulₛₗ]
  change (if bitEquiv (c i) then _ else 0) = bitEquiv (c i) • _
  cases bitEquiv (c i)
  · exact (zero_smul Bool _).symm
  · exact (one_smul Bool _).symm

/-- Expand a support mask into an ambient binary vector. -/
def expandSupportMask (n : ℕ) (support : List ℕ) (mask : List Bool) : List Bool :=
  (List.range n).map fun i => (support.zip mask).any fun p => p.1 == i && p.2

theorem expandSupportMask_restrict (n : ℕ) (support : List ℕ) (f : ℕ → Bool)
    (pad : List Bool) (hf : ∀ i < n, i ∉ support → f i = false) :
    expandSupportMask n support (support.map f ++ pad) = (List.range n).map f := by
  have hzip : support.zip (support.map f ++ pad) = support.map (fun i => (i, f i)) := by
    clear hf
    induction support with
    | nil => rfl
    | cons i rest ih => simp [ih]
  unfold expandSupportMask
  rw [hzip]
  apply List.map_congr_left
  intro i hi
  rw [Bool.eq_iff_iff, List.any_eq_true]
  simp only [List.mem_map, Bool.and_eq_true, Nat.beq_eq_true_eq]
  constructor
  · rintro ⟨p, ⟨j, _, rfl⟩, rfl, hj⟩
    exact hj
  · intro h
    have hs : i ∈ support := by
      by_contra hnot
      simp [hf i (List.mem_range.mp hi) hnot] at h
    exact ⟨(i, f i), ⟨i, hs, rfl⟩, rfl, h⟩

theorem expandSupportMask_zero_outside (n : ℕ) (support : List ℕ) (mask : List Bool)
    (i : Fin n) (hi : i.val ∉ support) :
    (expandSupportMask n support mask).getD i.val false = false := by
  have hindex : i.val < (expandSupportMask n support mask).length := by
    simpa [expandSupportMask] using i.isLt
  rw [List.getD_eq_getElem _ _ hindex]
  simp only [expandSupportMask, List.getElem_map, List.getElem_range]
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨⟨j, b⟩, hj, hb⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, Nat.beq_eq_true_eq] at hb
  exact hi (hb.1 ▸ (List.of_mem_zip hj).1)

theorem expandSupportMask_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    {n : A → ℕ} {support : A → List ℕ} {mask : A → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hs : ComputableInPolyTime support input (encList encUnary))
    (hm : ComputableInPolyTime mask input (encList encBool)) :
    ComputableInPolyTime (fun a => expandSupportMask (n a) (support a) (mask a)) input encBits := by
  let row := encPair input encUnary
  let entry := encPair encUnary encBool
  have hzip := (zip encUnary encBool).comp (hs.prod hm)
  have hi := (snd input encUnary).comp (fst row entry)
  have hp := snd row entry
  have htest := bool_and' (unary_beq' hp.fst' hi) hp.snd'
  exact mapToBitsWithInput (range.comp hn)
    (anyWith htest id' (hzip.comp (fst input encUnary)))

/-- Enumerate binary masks of the given width. -/
def supportMasks : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (supportMasks n).flatMap fun tail => [false :: tail, true :: tail]

theorem mem_supportMasks (mask : List Bool) (n : ℕ) :
    mask ∈ supportMasks n ↔ mask.length = n := by
  induction n generalizing mask with
  | zero => simp [supportMasks]
  | succ n ih =>
    cases mask with
    | nil => simp [supportMasks]
    | cons b mask => cases b <;> simp [supportMasks, List.mem_flatMap, ih]

/-- Enumerate the support masks for an ordered family of basis vectors. -/
def basisMasks (width : ℕ) : ℕ → List (List (List Bool))
  | 0 => [[]]
  | ell + 1 => (basisMasks width ell).flatMap fun tail =>
      (supportMasks width).map fun mask => mask :: tail

theorem mem_basisMasks (width ell : ℕ) (family : List (List Bool)) :
    family ∈ basisMasks width ell ↔ family.length = ell ∧
      ∀ mask ∈ family, mask.length = width := by
  induction ell generalizing family with
  | zero => cases family <;> simp [basisMasks]
  | succ ell ih =>
    cases family with
    | nil => simp [basisMasks]
    | cons mask tail =>
      simp only [basisMasks, List.mem_flatMap, List.mem_map, mem_supportMasks, List.cons.injEq,
        List.length_cons, Nat.succ.injEq, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨ts, hts, m, hm, rfl, rfl⟩
        obtain ⟨hl, hw⟩ := (ih ts).mp hts
        exact ⟨hl, hm, hw⟩
      · rintro ⟨hl, hm, hw⟩
        exact ⟨tail, (ih tail).mpr ⟨hl, hw⟩, mask, hm, rfl, rfl⟩

theorem exists_supportMask (n width : ℕ) (support : List ℕ) (f : ℕ → Bool)
    (hsize : support.length ≤ width) (hf : ∀ i < n, i ∉ support → f i = false) :
    ∃ mask ∈ supportMasks width, expandSupportMask n support mask = (List.range n).map f := by
  let pad := List.replicate (width - support.length) false
  refine ⟨support.map f ++ pad, (mem_supportMasks _ _).mpr ?_, ?_⟩
  · simp only [List.length_append, List.length_map, pad, List.length_replicate]
    omega
  · exact expandSupportMask_restrict n support f pad hf

theorem exists_basisMasks (n width ell : ℕ) (support : List ℕ) (basis : Fin ell → ℕ → Bool)
    (hsize : support.length ≤ width)
    (hf : ∀ j i, i < n → i ∉ support → basis j i = false) :
    ∃ family ∈ basisMasks width ell,
      family.map (expandSupportMask n support) =
        List.ofFn (fun j => (List.range n).map (basis j)) := by
  classical
  choose mask hmem heq using fun j => exists_supportMask n width support (basis j) hsize (hf j)
  refine ⟨List.ofFn mask, (mem_basisMasks _ _ _).mpr ⟨List.length_ofFn, ?_⟩, ?_⟩
  · intro row hr
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    exact (mem_supportMasks _ _).mp (hmem j)
  · rw [List.map_ofFn]
    exact congrArg List.ofFn (funext heq)

/-- Expand the fixed-size mask families on a list of coordinates. -/
def encodedCoordinateFamilies (width ell n : ℕ) (support : List ℕ) : List (List (List Bool)) :=
  (basisMasks width ell).map fun family => family.map (expandSupportMask n support)

theorem encodedCoordinateFamilies_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    (width ell : ℕ) {n : A → ℕ} {support : A → List ℕ}
    (hn : ComputableInPolyTime n input encUnary)
    (hs : ComputableInPolyTime support input (encList encUnary)) :
    ComputableInPolyTime (fun a => encodedCoordinateFamilies width ell (n a) (support a))
      input (encList (encList encBits)) := by
  let family := encList (encList encBool)
  let hp := fst input family
  let hsrc := hp.comp (fst (encPair input family) (encList encBool))
  exact mapWithInput (const (encOut := encList family) (basisMasks width ell))
    (mapWithInput (snd input family) (expandSupportMask_computableInPolyTime
      (hn.comp hsrc) (hs.comp hsrc) (snd (encPair input family) (encList encBool))))

/-- Expand each candidate family to vectors on the input's variable set. -/
def encodedSupportBases (k ell : ℕ) (w : List Bool) (es : List ℕ) : List (List (List Bool)) :=
  encodedCoordinateFamilies (3 * k) ell (wirePairPrefix w).length
    (BundledThreeLin.encodedTupleSupport w es)

theorem encodedSupportBases_computableInPolyTime (k ell : ℕ) :
    ComputableInPolyTime (fun p : List Bool × List ℕ => encodedSupportBases k ell p.1 p.2)
      (encPair encBits (encList encUnary)) (encList (encList encBits)) := by
  have hw := fst encBits (encList encUnary)
  have hes := snd encBits (encList encUnary)
  have hs := BundledThreeLin.encodedTupleSupport_computableInPolyTime hw hes
  have hn := length_bits.comp (wirePairPrefix_computableInPolyTime.comp hw)
  exact encodedCoordinateFamilies_computableInPolyTime (3 * k) ell hn hs

/-- Enumerate the combinations with nonzero coefficient vectors. -/
def nonzeroCombinations (ell n : ℕ) (rows : List (List Bool)) : List (List Bool) :=
  ((supportMasks ell).filter (· != List.replicate ell false)).map fun mask =>
    Cslib.BitString.listXorSelected n mask rows

open Cslib.BitString in
theorem mem_nonzeroCombinations_iff {ell n : ℕ}
    (basis : Fin ell → Fin n → ZMod 2) (word : List Bool) :
    word ∈ nonzeroCombinations ell n
        (List.ofFn fun i => List.ofFn ((toZModSpace (Fin n)).symm (basis i))) ↔
      ∃ c : Fin ell → ZMod 2, c ≠ 0 ∧
        word = List.ofFn ((toZModSpace (Fin n)).symm (∑ i, c i • basis i)) := by
  let enc (c : Fin ell → ZMod 2) := List.ofFn ((toZModSpace (Fin ell)).symm c)
  have hzero : enc 0 = List.replicate ell false := by
    rw [show enc 0 = List.ofFn ((toZModSpace (Fin ell)).symm 0) from rfl, map_zero]
    exact List.ofFn_const ell false
  have henc : Function.Injective enc :=
    List.ofFn_injective.comp (toZModSpace (Fin ell)).symm.injective
  have hmask (mask : List Bool) (hlen : mask.length = ell) : ∃ c, enc c = mask := by
    subst ell
    refine ⟨toZModSpace _ mask.get, ?_⟩
    rw [show enc _ = List.ofFn ((toZModSpace (Fin mask.length)).symm
      (toZModSpace (Fin mask.length) mask.get)) from rfl, LinearEquiv.symm_apply_apply]
    exact List.ofFn_get mask
  simp only [nonzeroCombinations, List.mem_map, List.mem_filter, mem_supportMasks,
    bne_iff_ne, ← hzero]
  constructor
  · rintro ⟨mask, ⟨hlen, hne⟩, rfl⟩
    obtain ⟨c, rfl⟩ := hmask mask hlen
    exact ⟨c, fun hc => hne (congrArg enc hc), xorSelected_eq_fieldSum c basis⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨enc c, ⟨List.length_ofFn, fun h => hc (henc h)⟩, xorSelected_eq_fieldSum c basis⟩

theorem nonzeroCombinations_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    (ell : ℕ) {n : A → ℕ} {rows : A → List (List Bool)}
    (hn : ComputableInPolyTime n input encUnary)
    (hr : ComputableInPolyTime rows input (encList encBits)) :
    ComputableInPolyTime (fun a => nonzeroCombinations ell (n a) (rows a)) input
      (encList encBits) := by
  let hp := fst input encBits
  exact mapWithInput (const (encOut := encList encBits)
    ((supportMasks ell).filter (· != List.replicate ell false)))
    (bitsXorSelected.comp ((hn.comp hp).prod ((snd input encBits).prod (hr.comp hp))))

/-- Test whether a word is in the span of a fixed number of generator rows. -/
def encodedSpanContains (count n : ℕ) (rows : List (List Bool)) (word : List Bool) : Bool :=
  (supportMasks count).any fun mask => Cslib.BitString.listXorSelected n mask rows == word

theorem encodedSpanContains_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    (count : ℕ) {n : A → ℕ} {rows : A → List (List Bool)} {word : A → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hr : ComputableInPolyTime rows input (encList encBits))
    (hw : ComputableInPolyTime word input encBits) :
    ComputableInPolyTime (fun a => encodedSpanContains count (n a) (rows a) (word a))
      input encBool := by
  let hp := fst input encBits
  have hsum := bitsXorSelected.comp ((hn.comp hp).prod ((snd input encBits).prod (hr.comp hp)))
  exact anyWith (hsum.beq (hw.comp hp)) id' (const (encOut := encList encBits) (supportMasks count))

open Cslib.BitString in
theorem encodedSpanContains_iff {count n : ℕ} (rows : Fin count → Fin n → ZMod 2)
    (v : Fin n → ZMod 2) :
    encodedSpanContains count n
      (List.ofFn fun j => List.ofFn ((toZModSpace (Fin n)).symm (rows j)))
      (List.ofFn ((toZModSpace (Fin n)).symm v)) = true ↔
      ∃ c : Fin count → ZMod 2, (∑ j, c j • rows j) = v := by
  unfold encodedSpanContains
  simp only [List.any_eq_true, mem_supportMasks, beq_iff_eq]
  constructor
  · rintro ⟨mask, hlen, heq⟩
    subst count
    let c := toZModSpace (Fin mask.length) mask.get
    have hmask : List.ofFn ((toZModSpace (Fin mask.length)).symm c) = mask := by
      dsimp only [c]
      rw [LinearEquiv.symm_apply_apply, List.ofFn_get]
    have hsum := (xorSelected_eq_fieldSum c rows).symm.trans
      ((congrArg (fun s => listXorSelected n s
        (List.ofFn fun j => List.ofFn ((toZModSpace (Fin n)).symm (rows j)))) hmask).trans heq)
    exact ⟨c, (toZModSpace (Fin n)).symm.injective (List.ofFn_injective hsum)⟩
  · rintro ⟨c, rfl⟩
    exact ⟨List.ofFn ((toZModSpace (Fin count)).symm c), List.length_ofFn,
      xorSelected_eq_fieldSum c rows⟩

open Cslib.BitString in
theorem encodedSpanContains_iff_mem_span {count n : ℕ}
    (rows : Fin count → Fin n → ZMod 2) (v : Fin n → ZMod 2) :
    encodedSpanContains count n
      (List.ofFn fun j => List.ofFn ((toZModSpace (Fin n)).symm (rows j)))
      (List.ofFn ((toZModSpace (Fin n)).symm v)) = true ↔
      v ∈ Submodule.span (ZMod 2) (Set.range rows) :=
  (encodedSpanContains_iff rows v).trans (Submodule.mem_span_range_iff_exists_fun _).symm

/-- Test inclusion of the span of one row family in the span of another. -/
def encodedSpanLE (count n : ℕ) (source target : List (List Bool)) : Bool :=
  source.all (encodedSpanContains count n target)

theorem encodedSpanLE_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    (count : ℕ) {n : A → ℕ} {source target : A → List (List Bool)}
    (hn : ComputableInPolyTime n input encUnary)
    (hs : ComputableInPolyTime source input (encList encBits))
    (ht : ComputableInPolyTime target input (encList encBits)) :
    ComputableInPolyTime (fun a => encodedSpanLE count (n a) (source a) (target a))
      input encBool := by
  let hp := fst input encBits
  exact allWith (encodedSpanContains_computableInPolyTime count (hn.comp hp) (ht.comp hp)
    (snd input encBits)) id' hs

open Cslib.BitString in
theorem encodedSpanLE_iff {d count n : ℕ} (source : Fin d → Fin n → ZMod 2)
    (target : Fin count → Fin n → ZMod 2) :
    encodedSpanLE count n
      (List.ofFn fun j => List.ofFn ((toZModSpace (Fin n)).symm (source j)))
      (List.ofFn fun j => List.ofFn ((toZModSpace (Fin n)).symm (target j))) = true ↔
      Submodule.span (ZMod 2) (Set.range source) ≤ Submodule.span (ZMod 2) (Set.range target) := by
  rw [encodedSpanLE, List.all_eq_true, Submodule.span_le]
  constructor
  · rintro h _ ⟨i, rfl⟩
    exact (encodedSpanContains_iff_mem_span target _).mp
      (h _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
  · intro h _ hw
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    exact (encodedSpanContains_iff_mem_span target _).mpr (h ⟨i, rfl⟩)

/-- Test whether two generator lists of the same size span the same subspace. -/
def encodedSpanEq (count n : ℕ) (rows other : List (List Bool)) : Bool :=
  encodedSpanLE count n rows other && encodedSpanLE count n other rows

theorem encodedSpanEq_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    (count : ℕ) {n : A → ℕ} {rows other : A → List (List Bool)}
    (hn : ComputableInPolyTime n input encUnary)
    (hr : ComputableInPolyTime rows input (encList encBits))
    (ho : ComputableInPolyTime other input (encList encBits)) :
    ComputableInPolyTime (fun a => encodedSpanEq count (n a) (rows a) (other a))
      input encBool :=
  bool_and' (encodedSpanLE_computableInPolyTime count hn hr ho)
    (encodedSpanLE_computableInPolyTime count hn ho hr)

open Cslib.BitString in
theorem encodedSpanEq_iff {count n : ℕ} (rows other : Fin count → Fin n → ZMod 2) :
    encodedSpanEq count n
      (List.ofFn fun j => List.ofFn ((toZModSpace (Fin n)).symm (rows j)))
      (List.ofFn fun j => List.ofFn ((toZModSpace (Fin n)).symm (other j))) = true ↔
      Submodule.span (ZMod 2) (Set.range rows) = Submodule.span (ZMod 2) (Set.range other) := by
  rw [encodedSpanEq, Bool.and_eq_true, encodedSpanLE_iff, encodedSpanLE_iff, le_antisymm_iff]

/-- Keep the first basis spanning each subspace in a table of candidate bases. -/
def encodedDistinctSpans (count n : ℕ) (rows : List (List (List Bool))) :
    List (List (List Bool)) :=
  (rows.zipIdx.filter fun p =>
    (rows.take p.2).all fun q => !encodedSpanEq count n p.1 q).map Prod.fst

theorem encodedDistinctSpans_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    (count : ℕ) {n : A → ℕ} {rows : A → List (List (List Bool))}
    (hn : ComputableInPolyTime n input encUnary)
    (hr : ComputableInPolyTime rows input (encList (encList encBits))) :
    ComputableInPolyTime (fun a => encodedDistinctSpans count (n a) (rows a))
      input (encList (encList encBits)) := by
  let basis := encList encBits
  let entry := encPair basis encUnary
  let arg := encPair input entry
  have ha := fst input entry
  have hp := snd input entry
  have hprefix := (takeUnary basis).comp ((hr.comp ha).prod hp.snd')
  have hsrc := fst arg basis
  have hcheck := encodedSpanEq_computableInPolyTime count (hn.comp (ha.comp hsrc))
    (hp.fst'.comp hsrc) (snd arg basis)
  have hkeep := allWith (bool_not.comp hcheck) id' hprefix
  have hfiltered := filterWithInput
    (test := fun a (p : List (List Bool) × ℕ) =>
      ((rows a).take p.2).all fun q => !encodedSpanEq count (n a) p.1 q)
    ((zipIdx basis).comp hr) hkeep
  exact mapWithInput hfiltered ((fst basis encUnary).comp hp)

theorem mem_encodedDistinctSpans (count n : ℕ) (rows : List (List (List Bool)))
    (basis : List (List Bool)) :
    basis ∈ encodedDistinctSpans count n rows ↔
      ∃ i : Fin rows.length, rows.get i = basis ∧
        ∀ j : Fin rows.length, j < i → encodedSpanEq count n basis (rows.get j) = false := by
  unfold encodedDistinctSpans
  constructor
  · intro h
    obtain ⟨⟨r, i⟩, hr, rfl⟩ := List.mem_map.mp h
    obtain ⟨hi, hkeep⟩ := List.mem_filter.mp hr
    obtain ⟨hlt, hrow⟩ := List.mem_zipIdx' hi
    refine ⟨⟨i, hlt⟩, hrow.symm, fun j hj => ?_⟩
    have hmem : rows.get j ∈ rows.take i :=
      List.mem_take_iff_getElem.mpr ⟨j.val, lt_min hj j.isLt, rfl⟩
    simpa only [Bool.not_eq_true'] using (List.all_eq_true.mp hkeep _ hmem)
  · rintro ⟨i, rfl, hkeep⟩
    apply List.mem_map.mpr
    refine ⟨(rows.get i, i.val), List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
    · exact List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem i.isLt)
    · apply List.all_eq_true.mpr
      intro r hr
      obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hr
      simpa only [Bool.not_eq_true', List.get_eq_getElem] using
        (hkeep ⟨j, (lt_min_iff.mp hj).2⟩ (lt_min_iff.mp hj).1)

theorem existsUnique_encodedDistinctSpan (count n : ℕ) (rows : List (List (List Bool)))
    {S : Type} (span : List (List Bool) → S)
    (hspan : ∀ p ∈ rows, ∀ q ∈ rows, encodedSpanEq count n p q = true ↔ span p = span q)
    (p : List (List Bool)) (hp : p ∈ rows) :
    ∃! q, q ∈ encodedDistinctSpans count n rows ∧ span q = span p := by
  classical
  let hasSpan (i : ℕ) := ∃ hi : i < rows.length, span rows[i] = span p
  have hex : ∃ i, hasSpan i := by
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hp
    exact ⟨i.val, i.isLt, congrArg span hi⟩
  let i := Nat.find hex
  obtain ⟨hi, hpi⟩ := Nat.find_spec hex
  refine ⟨rows[i], ⟨(mem_encodedDistinctSpans count n rows _).mpr ⟨⟨i, hi⟩, rfl, ?_⟩,
    hpi⟩, ?_⟩
  · intro j hj
    apply Bool.eq_false_iff.mpr
    intro he
    have h := (hspan _ (List.getElem_mem hi) _ (List.get_mem _ _)).mp he
    exact Nat.find_min hex hj ⟨j.isLt, h.symm.trans hpi⟩
  · rintro q ⟨hq, hqp⟩
    obtain ⟨j, hj, hbefore⟩ := (mem_encodedDistinctSpans count n rows q).mp hq
    have hjp : span (rows.get j) = span p := (congrArg span hj).trans hqp
    have hij : i ≤ j.val := Nat.find_min' hex ⟨j.isLt, hjp⟩
    rcases lt_or_eq_of_le hij with hlt | he
    · have hf := hbefore ⟨i, hi⟩ hlt
      have hqr : q ∈ rows := hj ▸ List.get_mem rows j
      exact False.elim (Bool.eq_false_iff.mp hf
        ((hspan q hqr _ (List.getElem_mem hi)).mpr (hqp.trans hpi.symm)))
    · exact hj.symm.trans (congrArg rows.get (Fin.ext he.symm))

theorem encodedDistinctSpans_nodup (count n : ℕ) (rows : List (List (List Bool)))
    (hrefl : ∀ p ∈ rows, encodedSpanEq count n p p = true) :
    (encodedDistinctSpans count n rows).Nodup := by
  unfold encodedDistinctSpans
  have hnd : rows.zipIdx.Nodup := (List.nodup_zipIdx_map_snd rows).of_map _
  apply List.Nodup.map_on _ (hnd.filter _)
  rintro ⟨p, i⟩ hi ⟨q, j⟩ hj heq
  change p = q at heq
  subst q
  obtain ⟨hi, hkeepi⟩ := List.mem_filter.mp hi
  obtain ⟨hj, hkeepj⟩ := List.mem_filter.mp hj
  obtain ⟨hil, hip⟩ := List.mem_zipIdx' hi
  obtain ⟨hjl, hjp⟩ := List.mem_zipIdx' hj
  have hpi : p ∈ rows := hip.symm ▸ List.getElem_mem hil
  have hbefore (a b : ℕ) (ha : a < rows.length) (hp : p = rows[a]) (hab : a < b)
      (hb : ((rows.take b).all fun q => !encodedSpanEq count n p q) = true) : False := by
    have hm : p ∈ rows.take b :=
      List.mem_take_iff_getElem.mpr ⟨a, lt_min hab ha, hp.symm⟩
    simpa [hrefl p hpi] using List.all_eq_true.mp hb p hm
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (hbefore i j hil hip hij hkeepj).elim
  · simp [hij]
  · exact (hbefore j i hjl hjp hij hkeepi).elim

theorem span_range_finAppend {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {a b : ℕ} (f : Fin a → M) (g : Fin b → M) :
    Submodule.span R (Set.range (Fin.append f g)) =
      Submodule.span R (Set.range f) ⊔ Submodule.span R (Set.range g) := by
  rw [← Submodule.span_union]
  congr 1
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact Or.inl ⟨j, by simp⟩
    · exact Or.inr ⟨j, by simp⟩
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨Fin.castAdd b j, by simp⟩
    · exact ⟨Fin.natAdd a j, by simp⟩

/-- A basis is independent exactly when no nonzero coefficient vector gives zero. -/
def encodedBasisIndependent (ell n : ℕ) (rows : List (List Bool)) : Bool :=
  (nonzeroCombinations ell n rows).all (· != List.replicate n false)

theorem encodedBasisIndependent_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    (ell : ℕ) {n : A → ℕ} {rows : A → List (List Bool)}
    (hn : ComputableInPolyTime n input encUnary)
    (hr : ComputableInPolyTime rows input (encList encBits)) :
    ComputableInPolyTime (fun a => encodedBasisIndependent ell (n a) (rows a)) input encBool := by
  have hz := (bitsReplicate false).comp (hn.comp (fst input encBits))
  exact allWith (bool_not.comp ((snd input encBits).beq hz)) id'
    (nonzeroCombinations_computableInPolyTime ell hn hr)

open Cslib.BitString in
theorem encodedBasisIndependent_iff {ell n : ℕ} (basis : Fin ell → Fin n → ZMod 2) :
    encodedBasisIndependent ell n
      (List.ofFn fun j => List.ofFn ((toZModSpace (Fin n)).symm (basis j))) = true ↔
      LinearIndependent (ZMod 2) basis := by
  classical
  let encode (v : Fin n → ZMod 2) := List.ofFn ((toZModSpace (Fin n)).symm v)
  have hinj : Function.Injective encode :=
    List.ofFn_injective.comp (toZModSpace (Fin n)).symm.injective
  have hzero : List.replicate n false = encode 0 := by
    unfold encode
    rw [map_zero]
    exact (List.ofFn_const n false).symm
  simp only [encodedBasisIndependent, List.all_eq_true, bne_iff_ne, hzero,
    mem_nonzeroCombinations_iff]
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h c hc j
    by_contra hne
    have hcn : c ≠ 0 := fun he => hne (congrFun he j)
    exact h _ ⟨c, hcn, congrArg encode hc.symm⟩ rfl
  · rintro h _ ⟨c, hc, rfl⟩ he
    exact hc (funext (h c (hinj he)))

/-- Enumerate distinct subspaces of dimension `ell` supported on the supplied coordinates. -/
def encodedCoordinateSubspaces (width ell n : ℕ) (support : List ℕ) :
    List (List (List Bool)) :=
  encodedDistinctSpans ell n
    ((encodedCoordinateFamilies width ell n support).filter (encodedBasisIndependent ell n))

theorem encodedCoordinateSubspaces_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    (width ell : ℕ) {n : A → ℕ} {support : A → List ℕ}
    (hn : ComputableInPolyTime n input encUnary)
    (hs : ComputableInPolyTime support input (encList encUnary)) :
    ComputableInPolyTime (fun a => encodedCoordinateSubspaces width ell (n a) (support a))
      input (encList (encList encBits)) := by
  let row := encList encBits
  have hc := encodedCoordinateFamilies_computableInPolyTime width ell hn hs
  have hi := encodedBasisIndependent_computableInPolyTime ell (hn.comp (fst input row))
    (snd input row)
  exact encodedDistinctSpans_computableInPolyTime ell hn (filterWithInput hc hi)

theorem mem_encodedCoordinateFamilies_shape (width ell n : ℕ) (support : List ℕ)
    (rows : List (List Bool)) (h : rows ∈ encodedCoordinateFamilies width ell n support) :
    rows.length = ell ∧ ∀ row ∈ rows, row.length = n ∧
      ∀ i : Fin n, i.val ∉ support → row.getD i.val false = false := by
  obtain ⟨family, hf, rfl⟩ := List.mem_map.mp h
  refine ⟨by simpa using ((mem_basisMasks width ell family).mp hf).1, ?_⟩
  intro row hrow
  obtain ⟨mask, _, rfl⟩ := List.mem_map.mp hrow
  exact ⟨by simp [expandSupportMask], expandSupportMask_zero_outside n support mask⟩

open Cslib.BitString in
theorem encodedCoordinateFamilies_mem_of_supported (width : ℕ) {ell n : ℕ}
    (support : List ℕ) (hsize : support.length ≤ width) (basis : Fin ell → Fin n → ZMod 2)
    (hs : ∀ j (i : Fin n), i.val ∉ support → basis j i = 0) :
    (List.ofFn fun j => List.ofFn ((toZModSpace (Fin n)).symm (basis j))) ∈
      encodedCoordinateFamilies width ell n support := by
  let bit (j : Fin ell) (i : ℕ) :=
    if h : i < n then (toZModSpace (Fin n)).symm (basis j) ⟨i, h⟩ else false
  have hbit (j : Fin ell) (i : ℕ) (hi : i < n) (hmiss : i ∉ support) : bit j i = false := by
    simp only [bit, hi, dite_true]
    change bitEquiv (basis j ⟨i, hi⟩) = false
    rw [hs j ⟨i, hi⟩ hmiss]
    rfl
  obtain ⟨family, hf, he⟩ := exists_basisMasks n width ell support bit hsize hbit
  refine List.mem_map.mpr ⟨family, hf, he.trans ?_⟩
  apply congrArg List.ofFn
  funext j
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    have hil : i < n := by simpa using hi
    simp [bit, hil]

theorem mem_encodedCoordinateSubspaces_basis (width ell n : ℕ) (support : List ℕ)
    (rows : List (List Bool)) (h : rows ∈ encodedCoordinateSubspaces width ell n support) :
    rows.length = ell ∧ encodedBasisIndependent ell n rows = true ∧
      ∀ row ∈ rows, row.length = n ∧ ∀ i : Fin n, i.val ∉ support → row.getD i.val false = false := by
  unfold encodedCoordinateSubspaces at h
  obtain ⟨i, hi, _⟩ := (mem_encodedDistinctSpans ell n _ rows).mp h
  have hr := List.mem_filter.mp (hi ▸ List.get_mem _ i)
  have hs := mem_encodedCoordinateFamilies_shape width ell n support rows hr.1
  exact ⟨hs.1, hr.2, hs.2⟩

open Cslib.BitString in
/-- Read a rectangular binary matrix as a family of vectors over `ZMod 2`. -/
def decodeCoordinateFamily (ell n : ℕ) (rows : List (List Bool)) :
    Fin ell → Fin n → ZMod 2 :=
  fun j => toZModSpace (Fin n) fun i => (rows.getD j.val []).getD i.val false

open Cslib.BitString in
theorem encode_decodeCoordinateFamily (ell n : ℕ) (rows : List (List Bool))
    (hlen : rows.length = ell) (hrow : ∀ row ∈ rows, row.length = n) :
    (List.ofFn fun j => List.ofFn ((toZModSpace (Fin n)).symm (decodeCoordinateFamily ell n rows j))) =
      rows := by
  apply List.ext_getElem
  · simp [hlen]
  · intro j hj hj'
    simp only [List.getElem_ofFn, decodeCoordinateFamily, LinearEquiv.symm_apply_apply]
    rw [List.getD_eq_getElem _ _ hj']
    apply List.ext_getElem
    · simp [hrow _ (List.getElem_mem hj')]
    · intro i hi hi'
      rw [List.getElem_ofFn, List.getD_eq_getElem _ _ hi']

theorem encodedCoordinateSubspaces_nodup (width ell n : ℕ) (support : List ℕ) :
    (encodedCoordinateSubspaces width ell n support).Nodup := by
  apply encodedDistinctSpans_nodup
  intro p hp
  have hs := mem_encodedCoordinateFamilies_shape width ell n support p (List.mem_filter.mp hp).1
  have he := encode_decodeCoordinateFamily ell n p hs.1 fun row hm => (hs.2 row hm).1
  rw [← he, encodedSpanEq_iff]

open Cslib.BitString in
theorem encodedCoordinateSubspace_span (width ell n : ℕ) (support : List ℕ)
    (rows : List (List Bool)) (h : rows ∈ encodedCoordinateSubspaces width ell n support) :
    let L := Submodule.span (ZMod 2) (Set.range (decodeCoordinateFamily ell n rows))
    Module.finrank (ZMod 2) L = ell ∧
      ∀ v ∈ L, ∀ i : Fin n, i.val ∉ support → v i = 0 := by
  obtain ⟨hlen, hind, hrow⟩ := mem_encodedCoordinateSubspaces_basis width ell n support rows h
  have he := encode_decodeCoordinateFamily ell n rows hlen fun row hm => (hrow row hm).1
  have hli : LinearIndependent (ZMod 2) (decodeCoordinateFamily ell n rows) :=
    (encodedBasisIndependent_iff _).mp (he.symm ▸ hind)
  refine ⟨by rw [finrank_span_eq_card hli, Fintype.card_fin], ?_⟩
  intro v hv i hi
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hv
  have hz (j : Fin ell) : decodeCoordinateFamily ell n rows j i = 0 := by
    have hj : j.val < rows.length := hlen.symm ▸ j.isLt
    change bitEquiv.symm ((rows.getD j.val []).getD i.val false) = 0
    rw [List.getD_eq_getElem _ _ hj, (hrow _ (List.getElem_mem hj)).2 i hi]
    rfl
  simp [Finset.sum_apply, hz]

open Cslib.BitString in
theorem existsUnique_encodedCoordinateSubspace (width ell n : ℕ) (support : List ℕ)
    (rows : List (List Bool)) (hr : rows ∈ encodedCoordinateFamilies width ell n support)
    (hi : encodedBasisIndependent ell n rows = true) :
    ∃! rep, rep ∈ encodedCoordinateSubspaces width ell n support ∧
      Submodule.span (ZMod 2) (Set.range (decodeCoordinateFamily ell n rep)) =
        Submodule.span (ZMod 2) (Set.range (decodeCoordinateFamily ell n rows)) := by
  unfold encodedCoordinateSubspaces
  refine existsUnique_encodedDistinctSpan ell n _
    (fun r => Submodule.span (ZMod 2) (Set.range (decodeCoordinateFamily ell n r))) ?_ rows
    (List.mem_filter.mpr ⟨hr, hi⟩)
  intro p hp q hq
  have hshape (r : List (List Bool)) (h : r ∈
      (encodedCoordinateFamilies width ell n support).filter (encodedBasisIndependent ell n)) :
      (List.ofFn fun j =>
        List.ofFn ((toZModSpace (Fin n)).symm (decodeCoordinateFamily ell n r j))) = r := by
    have hs := mem_encodedCoordinateFamilies_shape width ell n support r (List.mem_filter.mp h).1
    exact encode_decodeCoordinateFamily ell n r hs.1 fun row hm => (hs.2 row hm).1
  simpa only [hshape p hp, hshape q hq] using
    (encodedSpanEq_iff (decodeCoordinateFamily ell n p) (decodeCoordinateFamily ell n q))

open Cslib.BitString in
theorem existsUnique_encodedCoordinateSubspace_of_submodule (width ell n : ℕ)
    (support : List ℕ) (hsize : support.length ≤ width)
    (L : Submodule (ZMod 2) (Fin n → ZMod 2)) (hrank : Module.finrank (ZMod 2) L = ell)
    (hs : ∀ v ∈ L, ∀ i : Fin n, i.val ∉ support → v i = 0) :
    ∃! rep, rep ∈ encodedCoordinateSubspaces width ell n support ∧
      Submodule.span (ZMod 2) (Set.range (decodeCoordinateFamily ell n rep)) = L := by
  classical
  let b := Module.finBasisOfFinrankEq (ZMod 2) L hrank
  let basis : Fin ell → Fin n → ZMod 2 := fun j => b j
  have hspan : Submodule.span (ZMod 2) (Set.range basis) = L := by
    have h := Submodule.map_span L.subtype (Set.range (b : Fin ell → L))
    rw [b.span_eq, Submodule.map_subtype_top, ← Set.range_comp] at h
    exact h.symm
  have hli : LinearIndependent (ZMod 2) basis := b.linearIndependent.map' L.subtype (by simp)
  let rows := List.ofFn fun j => List.ofFn ((toZModSpace (Fin n)).symm (basis j))
  have hm : rows ∈ encodedCoordinateFamilies width ell n support :=
    encodedCoordinateFamilies_mem_of_supported width support hsize basis
      (fun j i hi => hs (basis j) (b j).prop i hi)
  have hdecode : decodeCoordinateFamily ell n rows = basis := by
    funext j
    unfold decodeCoordinateFamily
    have hj : j.val < rows.length := by simpa [rows] using j.isLt
    rw [List.getD_eq_getElem _ _ hj]
    simp only [rows, List.getElem_ofFn]
    have hbits : (fun i : Fin n => (List.ofFn ((toZModSpace (Fin n)).symm (basis j))).getD
        i.val false) = (toZModSpace (Fin n)).symm (basis j) := by
      funext i
      have hi : i.val < (List.ofFn ((toZModSpace (Fin n)).symm (basis j))).length := by simp
      rw [List.getD_eq_getElem _ _ hi, List.getElem_ofFn]
    rw [hbits, LinearEquiv.apply_symm_apply]
  simpa only [hdecode, hspan] using
    existsUnique_encodedCoordinateSubspace width ell n support rows hm
      ((encodedBasisIndependent_iff basis).mpr hli)

open Grassmann ThreeLin Boolean in
theorem encodedCoordinateSubspaces_filter_length (width ell n : ℕ)
    (V : Finset (Fin n)) (hV : V.card ≤ width)
    (Q : Submodule F2 (Space (Fin n))) (test : List (List Bool) → Bool)
    (htest : ∀ r ∈ encodedCoordinateSubspaces width ell n ((V.sort (· ≤ ·)).map Fin.val),
      test r = true ↔ Q ≤ Submodule.span F2 (Set.range (decodeCoordinateFamily ell n r))) :
    ((encodedCoordinateSubspaces width ell n ((V.sort (· ≤ ·)).map Fin.val)).filter test).length =
      (zoom ell Q (coordSpace V)).card := by
  classical
  let support := (V.sort (· ≤ ·)).map Fin.val
  let rows := (encodedCoordinateSubspaces width ell n support).filter test
  have hmem (i : Fin n) : i.val ∈ support ↔ i ∈ V := by
    simp [support, Fin.val_inj, Finset.mem_sort]
  have hsize : support.length ≤ width := by simpa [support] using hV
  let decode (r : List (List Bool)) := Submodule.span (ZMod 2)
    (Set.range (decodeCoordinateFamily ell n r))
  have hrow {r : List (List Bool)} (hr : r ∈ rows.toFinset) :
      r ∈ encodedCoordinateSubspaces width ell n support :=
    (List.mem_filter.mp (List.mem_toFinset.mp hr)).1
  let vertex (r : List (List Bool)) (hr : r ∈ rows.toFinset) : GrVertex ell (Space (Fin n)) :=
    ⟨decode r, (encodedCoordinateSubspace_span width ell n support r (hrow hr)).1⟩
  change rows.length = _
  rw [← List.toFinset_card_of_nodup ((encodedCoordinateSubspaces_nodup width ell n support).filter test)]
  refine Finset.card_bij vertex (fun r hr => ?_) (fun r hr s hs he => ?_) (fun L hL => ?_)
  · have hq := (htest r (hrow hr)).mp (List.mem_filter.mp (List.mem_toFinset.mp hr)).2
    refine mem_zoom.mpr ⟨hq, fun v hv => mem_coordSpace.mpr fun i hi => ?_⟩
    exact (encodedCoordinateSubspace_span width ell n support r (hrow hr)).2
      v hv i (fun hm => hi ((hmem i).mp hm))
  · have hd : decode r = decode s := congrArg (fun L : GrVertex ell (Space (Fin n)) => L.val) he
    obtain ⟨q, _, hq⟩ := existsUnique_encodedCoordinateSubspace_of_submodule width ell n support
      hsize (decode r) (vertex r hr).prop
      (encodedCoordinateSubspace_span width ell n support r (hrow hr)).2
    exact (hq r ⟨hrow hr, rfl⟩).trans (hq s ⟨hrow hs, hd.symm⟩).symm
  · obtain ⟨hlo, hle⟩ := mem_zoom.mp hL
    obtain ⟨r, ⟨hr, he⟩, _⟩ := existsUnique_encodedCoordinateSubspace_of_submodule width ell n
      support hsize L.val L.prop (fun v hv i hi =>
        mem_coordSpace.mp (hle hv) i (fun hm => hi ((hmem i).mpr hm)))
    have hkeep := (htest r hr).mpr (he.symm ▸ hlo)
    exact ⟨r, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hr, hkeep⟩), Subtype.ext he⟩

open Grassmann ThreeLin Boolean in
theorem encodedCoordinateSubspaces_length (width ell n : ℕ)
    (V : Finset (Fin n)) (hV : V.card ≤ width) :
    (encodedCoordinateSubspaces width ell n ((V.sort (· ≤ ·)).map Fin.val)).length =
      (zoom ell ⊥ (coordSpace V)).card := by
  simpa using encodedCoordinateSubspaces_filter_length width ell n V hV ⊥ (fun _ => true)
    (fun _ _ => by simp)

/-- Enumerate distinct coordinate subspaces that contain the given generators. -/
def encodedCoordinateExtensions (width ell n : ℕ) (support : List ℕ)
    (lower : List (List Bool)) : List (List (List Bool)) :=
  (encodedCoordinateSubspaces width ell n support).filter (encodedSpanLE ell n lower)

theorem encodedCoordinateExtensions_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    (width ell : ℕ) {n : A → ℕ} {support : A → List ℕ} {lower : A → List (List Bool)}
    (hn : ComputableInPolyTime n input encUnary)
    (hs : ComputableInPolyTime support input (encList encUnary))
    (hl : ComputableInPolyTime lower input (encList encBits)) :
    ComputableInPolyTime (fun a => encodedCoordinateExtensions width ell (n a) (support a) (lower a))
      input (encList (encList encBits)) := by
  let row := encList encBits
  let hp := fst input row
  exact filterWithInput (encodedCoordinateSubspaces_computableInPolyTime width ell hn hs)
    (encodedSpanLE_computableInPolyTime ell (hn.comp hp) (hl.comp hp) (snd input row))

open Grassmann ThreeLin Boolean Cslib.BitString in
theorem encodedCoordinateExtensions_length (width ell n : ℕ)
    (V : Finset (Fin n)) (hV : V.card ≤ width) {d : ℕ} (lower : Fin d → Fin n → ZMod 2) :
    (encodedCoordinateExtensions width ell n ((V.sort (· ≤ ·)).map Fin.val)
        (List.ofFn fun j => List.ofFn ((toZModSpace (Fin n)).symm (lower j)))).length =
      (zoom ell (Submodule.span F2 (Set.range lower)) (coordSpace V)).card := by
  apply encodedCoordinateSubspaces_filter_length width ell n V hV
  intro r hr
  obtain ⟨hlen, _, hrow⟩ := mem_encodedCoordinateSubspaces_basis width ell n _ r hr
  have he := encode_decodeCoordinateFamily ell n r hlen fun row hm => (hrow row hm).1
  simpa only [he] using encodedSpanLE_iff lower (decodeCoordinateFamily ell n r)

/-- Write the incidence rows of the equations in a tuple. -/
def encodedEquationRows (n : ℕ) (w : List Bool) (es : List ℕ) : List (List Bool) :=
  es.map fun e => (List.range n).map (BundledThreeLin.encodedIncidence w e)

open Cslib.BitString in
theorem encodedEquationRows_encode (I : BundledThreeLin) {k : ℕ} (es : Fin k → Fin I.m) :
    encodedEquationRows I.n I.encode (List.ofFn fun j => (es j).val) =
      List.ofFn fun j => List.ofFn ((toZModSpace (Fin I.n)).symm (I.inst.eqVec (es j))) := by
  rw [encodedEquationRows, List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [Function.comp_apply, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    let v : Fin I.n := ⟨i, by simpa using hj⟩
    change BundledThreeLin.encodedIncidence I.encode (es j) v =
      bitEquiv (I.inst.eqVec (es j) v)
    rw [BundledThreeLin.encodedIncidence_encode, ThreeLin.eqVec_apply]
    split <;> simp_all <;> rfl

theorem encodedEquationRows_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    {n : A → ℕ} {w : A → List Bool} {es : A → List ℕ}
    (hn : ComputableInPolyTime n input encUnary) (hw : ComputableInPolyTime w input encBits)
    (he : ComputableInPolyTime es input (encList encUnary)) :
    ComputableInPolyTime (fun a => encodedEquationRows (n a) (w a) (es a))
      input (encList encBits) := by
  let row := encPair input encUnary
  have hp := fst input encUnary
  have hsrc := hp.comp (fst row encUnary)
  exact mapWithInput he (mapToBitsWithInput (range.comp (hn.comp hp))
    (BundledThreeLin.encodedIncidence_computableInPolyTime (hw.comp hsrc)
      ((snd input encUnary).comp (fst row encUnary)) (snd row encUnary)))

/-- Test independence and exclude nonzero basis combinations in the equation span. -/
def encodedBasisValid (k ell n : ℕ) (equations basis : List (List Bool)) : Bool :=
  encodedBasisIndependent ell n basis &&
    (nonzeroCombinations ell n basis).all fun v =>
      (nonzeroCombinations k n equations).all (· != v)

open Cslib.BitString in
theorem encodedBasisValid_iff {k ell n : ℕ}
    (equations : Fin k → Fin n → ZMod 2) (basis : Fin ell → Fin n → ZMod 2) :
    encodedBasisValid k ell n
        (List.ofFn fun i => List.ofFn ((toZModSpace (Fin n)).symm (equations i)))
        (List.ofFn fun i => List.ofFn ((toZModSpace (Fin n)).symm (basis i))) = true ↔
      (∀ c : Fin ell → ZMod 2, (∑ i, c i • basis i) = 0 → c = 0) ∧
      (∀ (c : Fin ell → ZMod 2) (d : Fin k → ZMod 2),
        (∑ i, c i • basis i) = (∑ i, d i • equations i) → (∑ i, c i • basis i) = 0) := by
  classical
  let enc (x : Fin n → ZMod 2) := List.ofFn ((toZModSpace (Fin n)).symm x)
  have henc : Function.Injective enc :=
    List.ofFn_injective.comp (toZModSpace (Fin n)).symm.injective
  have hzero : List.replicate n false = enc 0 := by
    unfold enc
    rw [map_zero]
    exact (List.ofFn_const n false).symm
  simp only [encodedBasisValid, encodedBasisIndependent, Bool.and_eq_true, List.all_eq_true,
    mem_nonzeroCombinations_iff, bne_iff_ne, hzero]
  constructor
  · rintro ⟨ha, hb⟩
    have hindep (c : Fin ell → ZMod 2) (hc : (∑ i, c i • basis i) = 0) : c = 0 := by
      by_contra hne
      exact ha (enc 0) ⟨c, hne, congrArg enc hc.symm⟩ rfl
    refine ⟨hindep, fun c d heq => ?_⟩
    by_contra hne
    have hc : c ≠ 0 := by
      rintro rfl
      exact hne (by simp)
    have hd : d ≠ 0 := by
      rintro rfl
      exact hne (by simpa using heq)
    exact hb (enc (∑ i, c i • basis i)) ⟨c, hc, rfl⟩
      (enc (∑ i, d i • equations i)) ⟨d, hd, rfl⟩ (congrArg enc heq.symm)
  · rintro ⟨ha, hb⟩
    constructor
    · rintro _ ⟨c, hc, rfl⟩ h
      exact hc (ha c (henc h))
    · rintro _ ⟨c, hc, rfl⟩ _ ⟨d, _, rfl⟩ h
      exact hc (ha c (hb c d (henc h.symm)))

theorem encodedBasisValid_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    (k ell : ℕ) {n : A → ℕ} {equations basis : A → List (List Bool)}
    (hn : ComputableInPolyTime n input encUnary)
    (he : ComputableInPolyTime equations input (encList encBits))
    (hb : ComputableInPolyTime basis input (encList encBits)) :
    ComputableInPolyTime (fun a => encodedBasisValid k ell (n a) (equations a) (basis a))
      input encBool := by
  let row := encPair input encBits
  have hv := (snd input encBits).comp (fst row encBits)
  have htest := bool_not.comp ((snd row encBits).beq hv)
  have houter := nonzeroCombinations_computableInPolyTime ell hn hb
  have hinner := nonzeroCombinations_computableInPolyTime k hn he
  exact bool_and' (encodedBasisIndependent_computableInPolyTime ell hn hb)
    (allWith (allWith htest id' (hinner.comp (fst input encBits))) id' houter)

/-- Enumerate valid bases over the support of a given equation tuple. -/
def encodedValidBases (k ell : ℕ) (w : List Bool) (es : List ℕ) : List (List (List Bool)) :=
  let n := (wirePairPrefix w).length
  (encodedSupportBases k ell w es).filter (encodedBasisValid k ell n (encodedEquationRows n w es))

theorem encodedValidBases_computableInPolyTime (k ell : ℕ) :
    ComputableInPolyTime (fun p : List Bool × List ℕ => encodedValidBases k ell p.1 p.2)
      (encPair encBits (encList encUnary)) (encList (encList encBits)) := by
  let input := encPair encBits (encList encUnary)
  let basis := encList encBits
  have hp := fst input basis
  have hw := fst encBits (encList encUnary)
  have hes := snd encBits (encList encUnary)
  have hn := length_bits.comp (wirePairPrefix_computableInPolyTime.comp hw)
  have he := encodedEquationRows_computableInPolyTime hn hw hes
  exact filterWithInput (encodedSupportBases_computableInPolyTime k ell)
    (encodedBasisValid_computableInPolyTime k ell (hn.comp hp) (he.comp hp) (snd input basis))

/-- A presented vertex stores an equation tuple and an ordered basis on its support. -/
abbrev PresentedVertex := List ℕ × List (List Bool)

abbrev encPresentedVertex : PresentedVertex ↪ List Bool :=
  encPair (encList encUnary) (encList encBits)

/-- Compare the two spans that define the folding relation. -/
def encodedFoldRel (k ell : ℕ) (w : List Bool) (p q : PresentedVertex) : Bool :=
  let n := (wirePairPrefix w).length
  let equations := encodedEquationRows n w p.1 ++ encodedEquationRows n w q.1
  let count := ell + (k + k)
  (p.2.all (encodedSpanContains count n (q.2 ++ equations))) &&
    (q.2.all (encodedSpanContains count n (p.2 ++ equations)))

theorem encodedFoldRel_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    (k ell : ℕ) {w : A → List Bool} {p q : A → PresentedVertex}
    (hw : ComputableInPolyTime w input encBits)
    (hp : ComputableInPolyTime p input encPresentedVertex)
    (hq : ComputableInPolyTime q input encPresentedVertex) :
    ComputableInPolyTime (fun a => encodedFoldRel k ell (w a) (p a) (q a)) input encBool := by
  have hn := length_bits.comp (wirePairPrefix_computableInPolyTime.comp hw)
  have ep := encodedEquationRows_computableInPolyTime hn hw hp.fst'
  have eq := encodedEquationRows_computableInPolyTime hn hw hq.fst'
  have he := listAppend' ep eq
  have hsrc := fst input encBits
  have hv := snd input encBits
  have hleft := encodedSpanContains_computableInPolyTime (ell + (k + k)) (hn.comp hsrc)
    ((listAppend' hq.snd' he).comp hsrc) hv
  have hright := encodedSpanContains_computableInPolyTime (ell + (k + k)) (hn.comp hsrc)
    ((listAppend' hp.snd' he).comp hsrc) hv
  exact bool_and' (allWith hleft id' hp.snd') (allWith hright id' hq.snd')

open Cslib.BitString in
theorem encodedFoldRel_iff (I : BundledThreeLin) {k ell : ℕ}
    (ep eq : Fin k → Fin I.m) (p q : Fin ell → Fin I.n → ZMod 2) :
    let rows := fun v : Fin ell → Fin I.n → ZMod 2 =>
      List.ofFn fun j => List.ofFn ((toZModSpace (Fin I.n)).symm (v j))
    let H := Submodule.span (ZMod 2) (Set.range (I.inst.eqVec ∘ ep)) ⊔
      Submodule.span (ZMod 2) (Set.range (I.inst.eqVec ∘ eq))
    encodedFoldRel k ell I.encode (List.ofFn fun j => (ep j).val, rows p)
      (List.ofFn fun j => (eq j).val, rows q) = true ↔
      Submodule.span (ZMod 2) (Set.range p) ⊔ H = Submodule.span (ZMod 2) (Set.range q) ⊔ H := by
  let row (v : Fin I.n → ZMod 2) := List.ofFn ((toZModSpace (Fin I.n)).symm v)
  let er {a : ℕ} (f : Fin a → Fin I.n → ZMod 2) := List.ofFn fun j => row (f j)
  have happ {a b : ℕ} (f : Fin a → Fin I.n → ZMod 2) (g : Fin b → Fin I.n → ZMod 2) :
      er f ++ er g = er (Fin.append f g) := by
    simpa only [er, List.map_append, List.map_ofFn, Function.comp_def] using
      (congrArg (List.map row) (List.ofFn_fin_append f g)).symm
  have hn : (wirePairPrefix I.encode).length = I.n := by simp [BundledThreeLin.encode, unary]
  dsimp only
  simp only [encodedFoldRel, hn, encodedEquationRows_encode, Bool.and_eq_true]
  let common := er (I.inst.eqVec ∘ ep) ++ er (I.inst.eqVec ∘ eq)
  change (er p).all (encodedSpanContains (ell + (k + k)) I.n (er q ++ common)) = true ∧
    (er q).all (encodedSpanContains (ell + (k + k)) I.n (er p ++ common)) = true ↔ _
  dsimp only [common]
  rw [happ (I.inst.eqVec ∘ ep) (I.inst.eqVec ∘ eq),
    happ q _, happ p _]
  simp only [er, List.all_eq_true, List.mem_ofFn, forall_exists_index,
    forall_apply_eq_imp_iff]
  simp only [row, encodedSpanContains_iff_mem_span, span_range_finAppend]
  constructor
  · rintro ⟨hp, hq⟩
    exact le_antisymm
      (sup_le ((Submodule.span_le).mpr (Set.range_subset_iff.mpr hp)) le_sup_right)
      (sup_le ((Submodule.span_le).mpr (Set.range_subset_iff.mpr hq)) le_sup_right)
  · intro h
    constructor
    · intro j
      rw [← h]
      exact Submodule.mem_sup_left (Submodule.subset_span ⟨j, rfl⟩)
    · intro j
      rw [h]
      exact Submodule.mem_sup_left (Submodule.subset_span ⟨j, rfl⟩)

theorem span_encodedEquationFamily (I : BundledThreeLin) {k : ℕ}
    (U : Finset (Fin I.m)) (es : Fin k → Fin I.m)
    (he : List.ofFn (fun j => (es j).val) = (U.sort (· ≤ ·)).map Fin.val) :
    Submodule.span (ZMod 2) (Set.range (I.inst.eqVec ∘ es)) = I.inst.eqSpace U := by
  have hlist : List.ofFn es = U.sort (· ≤ ·) :=
    (List.map_injective_iff.mpr Fin.val_injective) (by simpa only [List.map_ofFn,
      Function.comp_def] using he)
  rw [I.inst.eqSpace_eq_span_range]
  congr 1
  ext x
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨⟨es j, ?_⟩, rfl⟩
    exact (Finset.mem_sort (· ≤ ·)).mp (hlist ▸ List.mem_ofFn.mpr ⟨j, rfl⟩)
  · rintro ⟨⟨e, he⟩, rfl⟩
    have hm : e ∈ List.ofFn es := hlist.symm ▸ (Finset.mem_sort (· ≤ ·)).mpr he
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hm
    exact ⟨j, rfl⟩

theorem ofFn_sortedEquationFamily {m k : ℕ} (U : Finset (Fin m)) (hU : U.card = k) :
    List.ofFn (fun j => (U.orderEmbOfFin hU j).val) = (U.sort (· ≤ ·)).map Fin.val := by
  simpa only [← List.ofFn_eq_map, List.map_ofFn, Function.comp_def] using
    congrArg (List.map Fin.val) (Finset.listMap_orderEmbOfFin_finRange U hU)

open Cslib.BitString ThreeLin.FoldedEnumerate in
theorem encodedFoldRel_iff_pFoldRel (I : BundledThreeLin) {k ell : ℕ}
    (p q : PVertex I.inst k ell) (ep eq : Fin k → Fin I.m)
    (hp : List.ofFn (fun j => (ep j).val) = (p.U.sort (· ≤ ·)).map Fin.val)
    (hq : List.ofFn (fun j => (eq j).val) = (q.U.sort (· ≤ ·)).map Fin.val) :
    encodedFoldRel k ell I.encode
      ((p.U.sort (· ≤ ·)).map Fin.val,
        List.ofFn fun j => List.ofFn ((toZModSpace (Fin I.n)).symm (p.basis j)))
      ((q.U.sort (· ≤ ·)).map Fin.val,
        List.ofFn fun j => List.ofFn ((toZModSpace (Fin I.n)).symm (q.basis j))) = true ↔
      PFoldRel p q := by
  have hfold := encodedFoldRel_iff I ep eq p.basis q.basis
  dsimp only at hfold
  rw [← hp, ← hq, hfold, span_encodedEquationFamily I p.U ep hp,
    span_encodedEquationFamily I q.U eq hq, PFoldRel, spanF_foldGens, spanF_foldGens]
  change p.L ⊔ (I.inst.eqSpace p.U ⊔ I.inst.eqSpace q.U) =
      q.L ⊔ (I.inst.eqSpace p.U ⊔ I.inst.eqSpace q.U) ↔
    p.L ⊔ I.inst.eqSpace p.U ⊔ I.inst.eqSpace q.U =
      q.L ⊔ I.inst.eqSpace q.U ⊔ I.inst.eqSpace p.U
  rw [sup_assoc, sup_assoc, sup_comm (I.inst.eqSpace q.U) (I.inst.eqSpace p.U)]

/-- Emit all presented vertices before identifying equivalent bases. -/
def encodedPresentedVertices (k ell : ℕ) (w : List Bool) : List PresentedVertex :=
  (BundledThreeLin.encodedLegitTuples k w).flatMap fun es =>
    (encodedValidBases k ell w es).map fun basis => (es, basis)

theorem encodedPresentedVertices_computableInPolyTime (k ell : ℕ) :
    ComputableInPolyTime (encodedPresentedVertices k ell) encBits
      (encList encPresentedVertex) := by
  let tuple := encList encUnary
  let basis := encList encBits
  let input := encPair encBits tuple
  have hp := fst input basis
  have hpair := ((snd encBits tuple).comp hp).prod (snd input basis)
  exact flatMapWithInput (BundledThreeLin.encodedLegitTuples_computableInPolyTime k)
    (mapWithInput (encodedValidBases_computableInPolyTime k ell) hpair)

/-- Retain the first presented vertex in each folding class. -/
def encodedFoldedVertices (k ell : ℕ) (w : List Bool) : List PresentedVertex :=
  let rows := encodedPresentedVertices k ell w
  (rows.zipIdx.filter fun p =>
    (rows.take p.2).all fun q => !encodedFoldRel k ell w p.1 q).map Prod.fst

theorem encodedFoldedVertices_computableInPolyTime (k ell : ℕ) :
    ComputableInPolyTime (encodedFoldedVertices k ell) encBits
      (encList encPresentedVertex) := by
  let entry := encPair encPresentedVertex encUnary
  let input := encPair encBits entry
  have hrows := encodedPresentedVertices_computableInPolyTime k ell
  have hw := fst encBits entry
  have hp := snd encBits entry
  have hprefix := (takeUnary encPresentedVertex).comp ((hrows.comp hw).prod hp.snd')
  have hsrc := fst input encPresentedVertex
  have hcheck := encodedFoldRel_computableInPolyTime k ell
    (hw.comp hsrc) (hp.fst'.comp hsrc) (snd input encPresentedVertex)
  have hkeep := allWith (bool_not.comp hcheck) id' hprefix
  have hfiltered := filterWithInput
    (test := fun w (p : PresentedVertex × ℕ) =>
      ((encodedPresentedVertices k ell w).take p.2).all fun q => !encodedFoldRel k ell w p.1 q)
    ((zipIdx encPresentedVertex).comp hrows) hkeep
  exact mapWithInput hfiltered ((fst encPresentedVertex encUnary).comp (snd encBits entry))

/-- Read the representative used for a left vertex of the folded game. -/
def encodedFoldedVertexAt (k ell : ℕ) (w : List Bool) (i : ℕ) : PresentedVertex :=
  (encodedFoldedVertices k ell w).getD i ([], [])

theorem encodedFoldedVertexAt_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    (k ell : ℕ) {w : A → List Bool} {i : A → ℕ}
    (hw : ComputableInPolyTime w input encBits)
    (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun a => encodedFoldedVertexAt k ell (w a) (i a))
      input encPresentedVertex :=
  optionGetDWithInput (getElem? (encA := encPresentedVertex)
    ((encodedFoldedVertices_computableInPolyTime k ell).comp hw) hi) (const ([], []))

theorem mem_encodedFoldedVertices (k ell : ℕ) (w : List Bool) (p : PresentedVertex) :
    p ∈ encodedFoldedVertices k ell w ↔
      let rows := encodedPresentedVertices k ell w
      ∃ i : Fin rows.length, rows.get i = p ∧
        ∀ j : Fin rows.length, j < i → encodedFoldRel k ell w p (rows.get j) = false := by
  let rows := encodedPresentedVertices k ell w
  unfold encodedFoldedVertices
  dsimp only
  constructor
  · intro h
    obtain ⟨⟨r, i⟩, hr, rfl⟩ := List.mem_map.mp h
    obtain ⟨hi, hkeep⟩ := List.mem_filter.mp hr
    obtain ⟨hlt, hrow⟩ := List.mem_zipIdx' hi
    refine ⟨⟨i, hlt⟩, hrow.symm, fun j hj => ?_⟩
    have hmem : rows.get j ∈ rows.take i :=
      List.mem_take_iff_getElem.mpr ⟨j.val, lt_min hj j.isLt, rfl⟩
    simpa only [Bool.not_eq_true'] using (List.all_eq_true.mp hkeep _ hmem)
  · rintro ⟨i, rfl, hkeep⟩
    apply List.mem_map.mpr
    refine ⟨(rows.get i, i.val), List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
    · exact List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem i.isLt)
    · apply List.all_eq_true.mpr
      intro r hr
      obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hr
      simpa only [Bool.not_eq_true', List.get_eq_getElem, rows] using
        (hkeep ⟨j, (lt_min_iff.mp hj).2⟩ (lt_min_iff.mp hj).1)

theorem encodedFoldedVertices_nodup (k ell : ℕ) (w : List Bool)
    (hrefl : ∀ p ∈ encodedPresentedVertices k ell w, encodedFoldRel k ell w p p = true) :
    (encodedFoldedVertices k ell w).Nodup := by
  unfold encodedFoldedVertices
  dsimp only
  let rows := encodedPresentedVertices k ell w
  have hnd : rows.zipIdx.Nodup := (List.nodup_zipIdx_map_snd rows).of_map _
  apply List.Nodup.map_on _ (hnd.filter _)
  rintro ⟨p, i⟩ hi ⟨q, j⟩ hj heq
  change p = q at heq
  subst q
  obtain ⟨hi, hkeepi⟩ := List.mem_filter.mp hi
  obtain ⟨hj, hkeepj⟩ := List.mem_filter.mp hj
  obtain ⟨hil, hip⟩ := List.mem_zipIdx' hi
  obtain ⟨hjl, hjp⟩ := List.mem_zipIdx' hj
  have hself : encodedFoldRel k ell w p p = true := hrefl _ (hip.symm ▸ List.getElem_mem hil)
  rcases lt_trichotomy i j with hlt | he | hgt
  · have hm : p ∈ rows.take j := List.mem_take_iff_getElem.mpr
      ⟨i, lt_min hlt hil, hip.symm⟩
    have hf := List.all_eq_true.mp hkeepj p hm
    simp [hself] at hf
  · exact congrArg (Prod.mk p) he
  · have hm : p ∈ rows.take i := List.mem_take_iff_getElem.mpr
      ⟨j, lt_min hgt hjl, hjp.symm⟩
    have hf := List.all_eq_true.mp hkeepi p hm
    simp [hself] at hf

theorem exists_encodedFoldedRepresentative (k ell : ℕ) (w : List Bool)
    (p : PresentedVertex) (hp : p ∈ encodedPresentedVertices k ell w)
    (hrefl : encodedFoldRel k ell w p p = true)
    (htrans : ∀ q r, encodedFoldRel k ell w p q = true →
      encodedFoldRel k ell w q r = true → q ∈ encodedPresentedVertices k ell w →
        r ∈ encodedPresentedVertices k ell w → encodedFoldRel k ell w p r = true) :
    ∃ q ∈ encodedFoldedVertices k ell w, encodedFoldRel k ell w p q = true := by
  let rows := encodedPresentedVertices k ell w
  let related (i : ℕ) := ∃ hi : i < rows.length, encodedFoldRel k ell w p rows[i] = true
  have hex : ∃ i, related i := by
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hp
    change rows.get i = p at hi
    exact ⟨i.val, i.isLt, by simpa only [← List.get_eq_getElem, hi] using hrefl⟩
  let i := Nat.find hex
  obtain ⟨hi, hpi⟩ := Nat.find_spec hex
  refine ⟨rows[i], (mem_encodedFoldedVertices k ell w _).mpr ⟨⟨i, hi⟩, rfl, ?_⟩, hpi⟩
  intro j hj
  apply Bool.eq_false_iff.mpr
  intro h
  exact (Nat.find_min hex hj) ⟨j.isLt, htrans _ _ hpi h (List.getElem_mem hi) (List.get_mem _ _)⟩

theorem encodedFoldedRepresentative_unique (k ell : ℕ) (w : List Bool)
    {p q : PresentedVertex} (hp : p ∈ encodedFoldedVertices k ell w)
    (hq : q ∈ encodedFoldedVertices k ell w)
    (hsymm : encodedFoldRel k ell w p q = true → encodedFoldRel k ell w q p = true)
    (hpq : encodedFoldRel k ell w p q = true) : p = q := by
  obtain ⟨i, hi, hbefore⟩ := (mem_encodedFoldedVertices k ell w p).mp hp
  obtain ⟨j, hj, hbefore'⟩ := (mem_encodedFoldedVertices k ell w q).mp hq
  rcases lt_trichotomy i j with hij | hij | hij
  · have hf := hbefore' i hij
    rw [hi, hsymm hpq] at hf
    contradiction
  · exact hi.symm.trans (hij ▸ hj)
  · have hf := hbefore j hij
    rw [hj, hpq] at hf
    contradiction

theorem mem_encodedPresentedVertices (k ell : ℕ) (w : List Bool) (es : List ℕ)
    (basis : List (List Bool)) :
    (es, basis) ∈ encodedPresentedVertices k ell w ↔
      es ∈ BundledThreeLin.encodedLegitTuples k w ∧ basis ∈ encodedValidBases k ell w es := by
  simp [encodedPresentedVertices, List.mem_flatMap, List.mem_map]

open Cslib.BitString BundledThreeLin in
theorem mem_encodedPresentedVertices_of_basis (I : BundledThreeLin) {k ell : ℕ}
    (U : ↥(I.inst.legitTuples k)) (eqs : Fin k → Fin I.m)
    (heqs : List.ofFn (fun j => (eqs j).val) = (U.val.sort (· ≤ ·)).map Fin.val)
    (basis : Fin ell → Fin I.n → ZMod 2)
    (hs : ∀ j i, i ∉ U.val.biUnion I.inst.vars → basis j i = 0)
    (ha : ∀ c : Fin ell → ZMod 2, (∑ j, c j • basis j) = 0 → c = 0)
    (hb : ∀ (c : Fin ell → ZMod 2) (d : Fin k → ZMod 2),
      (∑ j, c j • basis j) = (∑ j, d j • I.inst.eqVec (eqs j)) → (∑ j, c j • basis j) = 0) :
    ((U.val.sort (· ≤ ·)).map Fin.val,
      List.ofFn fun j => List.ofFn ((toZModSpace (Fin I.n)).symm (basis j))) ∈
      encodedPresentedVertices k ell I.encode := by
  let es := (U.val.sort (· ≤ ·)).map Fin.val
  let support := encodedTupleSupport I.encode es
  let rows := List.ofFn fun j => List.ofFn ((toZModSpace (Fin I.n)).symm (basis j))
  apply (mem_encodedPresentedVertices k ell I.encode es rows).mpr
  refine ⟨(mem_encodedLegitTuples_sort I k U).mpr U.prop, ?_⟩
  change rows ∈ encodedValidBases k ell I.encode es
  have hn : (wirePairPrefix I.encode).length = I.n := by simp [encode, unary]
  simp only [encodedValidBases, hn, List.mem_filter]
  constructor
  · let bits (j : Fin ell) (i : ℕ) : Bool :=
      if hi : i < I.n then bitEquiv (basis j ⟨i, hi⟩) else false
    have hsize : support.length ≤ 3 * k := (length_encodedTupleSupport I k U).le
    have hzero j i (hi : i < I.n) (hnot : i ∉ support) : bits j i = false := by
      let v : Fin I.n := ⟨i, hi⟩
      have hv : v ∉ U.val.biUnion I.inst.vars := fun h =>
        hnot ((mem_encodedTupleSupport_encode I U.val v).mpr (Finset.mem_biUnion.mp h))
      simp only [bits, dif_pos hi]
      change bitEquiv (basis j v) = false
      rw [hs j v hv]
      rfl
    obtain ⟨family, hmem, hfamily⟩ := exists_basisMasks I.n (3 * k) ell support bits hsize hzero
    simp only [encodedSupportBases, encodedCoordinateFamilies, hn, List.mem_map]
    refine ⟨family, hmem, hfamily.trans ?_⟩
    apply congrArg List.ofFn
    funext j
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      have hlt : i < I.n := by simpa using hj
      simp [bits, hlt]
      rfl
  · change List.ofFn (fun j => (eqs j).val) = es at heqs
    rw [← heqs, encodedEquationRows_encode]
    exact (encodedBasisValid_iff (fun j => I.inst.eqVec (eqs j)) basis).mpr ⟨ha, hb⟩

open Cslib.BitString BundledThreeLin in
theorem decode_encodedSupportBasis (I : BundledThreeLin) {k ell : ℕ}
    (U : Finset (Fin I.m)) (rows : List (List Bool))
    (hr : rows ∈ encodedSupportBases k ell I.encode ((U.sort (· ≤ ·)).map Fin.val)) :
    ∃ basis : Fin ell → Fin I.n → ZMod 2,
      rows = List.ofFn (fun j => List.ofFn ((toZModSpace (Fin I.n)).symm (basis j))) ∧
      ∀ j i, i ∉ U.biUnion I.inst.vars → basis j i = 0 := by
  let support := encodedTupleSupport I.encode ((U.sort (· ≤ ·)).map Fin.val)
  have hn : (wirePairPrefix I.encode).length = I.n := by simp [encode, unary]
  simp only [encodedSupportBases, encodedCoordinateFamilies, hn, List.mem_map] at hr
  obtain ⟨family, hmem, rfl⟩ := hr
  have hlen := ((mem_basisMasks _ _ _).mp hmem).1
  let mask (j : Fin ell) : List Bool := family.get (j.cast hlen.symm)
  let bits (j : Fin ell) (i : Fin I.n) :=
    (expandSupportMask I.n support (mask j)).getD i.val false
  refine ⟨fun j => toZModSpace (Fin I.n) (bits j), ?_, ?_⟩
  · have hfamily : List.ofFn mask = family := by
      subst ell
      exact List.ofFn_get family
    conv_lhs => rw [← hfamily, List.map_ofFn]
    apply congrArg List.ofFn
    funext j
    rw [LinearEquiv.symm_apply_apply]
    apply List.ext_getElem
    · simp [expandSupportMask]
    · intro i hi hj
      simp only [List.getElem_ofFn, Function.comp_apply]
      change (expandSupportMask I.n support (mask j))[i] =
        (expandSupportMask I.n support (mask j)).getD i false
      exact (List.getD_eq_getElem _ _ hi).symm
  · intro j i hi
    have hnot : i.val ∉ support := fun hm =>
      hi (Finset.mem_biUnion.mpr ((mem_encodedTupleSupport_encode I U i).mp hm))
    change bitEquiv.symm ((expandSupportMask I.n support (mask j)).getD i.val false) = 0
    rw [expandSupportMask_zero_outside _ _ _ i hnot]
    rfl

open Cslib.BitString BundledThreeLin in
theorem mem_encodedPresentedVertices_iff_basis (I : BundledThreeLin) {k ell : ℕ}
    (U : ↥(I.inst.legitTuples k)) (eqs : Fin k → Fin I.m)
    (heqs : List.ofFn (fun j => (eqs j).val) = (U.val.sort (· ≤ ·)).map Fin.val)
    (rows : List (List Bool)) :
    ((U.val.sort (· ≤ ·)).map Fin.val, rows) ∈ encodedPresentedVertices k ell I.encode ↔
      ∃ basis : Fin ell → Fin I.n → ZMod 2,
        rows = List.ofFn (fun j => List.ofFn ((toZModSpace (Fin I.n)).symm (basis j))) ∧
        (∀ j i, i ∉ U.val.biUnion I.inst.vars → basis j i = 0) ∧
        (∀ c : Fin ell → ZMod 2, (∑ j, c j • basis j) = 0 → c = 0) ∧
        (∀ (c : Fin ell → ZMod 2) (d : Fin k → ZMod 2),
          (∑ j, c j • basis j) = (∑ j, d j • I.inst.eqVec (eqs j)) →
            (∑ j, c j • basis j) = 0) := by
  constructor
  · intro h
    have hvalid := ((mem_encodedPresentedVertices k ell I.encode _ _).mp h).2
    have hn : (wirePairPrefix I.encode).length = I.n := by simp [encode, unary]
    simp only [encodedValidBases, hn, List.mem_filter] at hvalid
    obtain ⟨basis, hrows, hs⟩ := decode_encodedSupportBasis I U.val rows hvalid.1
    have htest := hvalid.2
    rw [← heqs, encodedEquationRows_encode, hrows] at htest
    exact ⟨basis, hrows, hs, (encodedBasisValid_iff _ _).mp htest⟩
  · rintro ⟨basis, rfl, hs, ha, hb⟩
    exact mem_encodedPresentedVertices_of_basis I U eqs heqs basis hs ha hb

open Cslib.BitString ThreeLin.FoldedEnumerate in
/-- Encode a mathematical presented vertex in the Frontier table format. -/
def encodePresentedVertex {I : BundledThreeLin} {k ell : ℕ}
    (p : PVertex I.inst k ell) : PresentedVertex :=
  ((p.U.sort (· ≤ ·)).map Fin.val,
    List.ofFn fun j => List.ofFn ((toZModSpace (Fin I.n)).symm (p.basis j)))

open ThreeLin.FoldedEnumerate in
theorem encodePresentedVertex_mem {I : BundledThreeLin} {k ell : ℕ}
    (p : PVertex I.inst k ell) :
    encodePresentedVertex p ∈ encodedPresentedVertices k ell I.encode := by
  let U : ↥(I.inst.legitTuples k) :=
    ⟨p.U, ThreeLin.mem_legitTuples.mpr ⟨p.card_U, p.legit, p.legitB⟩⟩
  let e := (p.U.orderIsoOfFin p.card_U).toEquiv
  refine mem_encodedPresentedVertices_of_basis I U (p.U.orderEmbOfFin p.card_U)
    (ofFn_sortedEquationFamily p.U p.card_U) p.basis p.prop.2.2.2.2.1 ?_ ?_
  · intro c hc
    exact funext (p.prop.2.2.2.1 c hc)
  · intro c d h
    apply p.prop.2.2.2.2.2 c (d ∘ e.symm)
    refine h.trans ?_
    symm
    apply Fintype.sum_equiv e.symm
    intro j
    simp only [Function.comp_apply]
    congr 2
    exact congrArg Subtype.val (e.apply_symm_apply j).symm

open ThreeLin.FoldedEnumerate BundledThreeLin in
theorem exists_encodePresentedVertex {I : BundledThreeLin} {k ell : ℕ}
    (r : PresentedVertex) (hr : r ∈ encodedPresentedVertices k ell I.encode) :
    ∃ p : PVertex I.inst k ell, encodePresentedVertex p = r := by
  rcases r with ⟨es, rows⟩
  have htuple := ((mem_encodedPresentedVertices k ell I.encode es rows).mp hr).1
  obtain ⟨U, hU, rfl⟩ := (mem_encodedLegitTuples_iff I k es).mp htuple
  obtain ⟨hk, hlegit, hlegitB⟩ := ThreeLin.mem_legitTuples.mp hU
  let e := (U.orderIsoOfFin hk).toEquiv
  obtain ⟨basis, hrows, hs, ha, hb⟩ :=
    (mem_encodedPresentedVertices_iff_basis I ⟨U, hU⟩ (U.orderEmbOfFin hk)
      (ofFn_sortedEquationFamily U hk) rows).mp hr
  have hspan (d : ↥U → ZMod 2) :
      (∑ j, d (e j) • I.inst.eqVec (U.orderEmbOfFin hk j)) =
        ∑ z : ↥U, d z • I.inst.eqVec z.val := by
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  let p : PVertex I.inst k ell := ⟨(U, basis), hk, hlegit, hlegitB,
    fun c h j => congrFun (ha c h) j, hs,
    fun c d h => hb c (d ∘ e) (h.trans (hspan d).symm)⟩
  exact ⟨p, Prod.ext rfl hrows.symm⟩

open ThreeLin.FoldedEnumerate in
theorem encodedFoldRel_encodePresentedVertex {I : BundledThreeLin} {k ell : ℕ}
    (p q : PVertex I.inst k ell) :
    encodedFoldRel k ell I.encode (encodePresentedVertex p) (encodePresentedVertex q) = true ↔
      PFoldRel p q :=
  encodedFoldRel_iff_pFoldRel I p q (p.U.orderEmbOfFin p.card_U) (q.U.orderEmbOfFin q.card_U)
    (ofFn_sortedEquationFamily p.U p.card_U) (ofFn_sortedEquationFamily q.U q.card_U)

open ThreeLin.FoldedEnumerate in
theorem existsUnique_encodedFoldedClassRow {I : BundledThreeLin} {k ell : ℕ}
    (hthin : I.inst.PairwiseThin) (c : PClass hthin k ell) :
    ∃! row : PresentedVertex, row ∈ encodedFoldedVertices k ell I.encode ∧
      ∃ q : PVertex I.inst k ell, encodePresentedVertex q = row ∧ PClass.mk q = c := by
  induction c using Quotient.ind with
  | _ p =>
    let R := encodedFoldRel k ell I.encode
    have hrel (a b : PVertex I.inst k ell) :
        R (encodePresentedVertex a) (encodePresentedVertex b) = true ↔
          (PClass.mk a : PClass hthin k ell) = PClass.mk b :=
      (encodedFoldRel_encodePresentedVertex a b).trans PClass.mk_eq_mk_iff.symm
    have htrans (r s : PresentedVertex) (hr : R (encodePresentedVertex p) r = true)
        (hs : R r s = true) (hrm : r ∈ encodedPresentedVertices k ell I.encode)
        (hsm : s ∈ encodedPresentedVertices k ell I.encode) :
        R (encodePresentedVertex p) s = true := by
      obtain ⟨a, rfl⟩ := exists_encodePresentedVertex r hrm
      obtain ⟨b, rfl⟩ := exists_encodePresentedVertex s hsm
      exact (hrel p b).mpr (((hrel p a).mp hr).trans ((hrel a b).mp hs))
    obtain ⟨r, hri, hpi⟩ := exists_encodedFoldedRepresentative k ell I.encode
      (encodePresentedVertex p) (encodePresentedVertex_mem p) ((hrel p p).mpr rfl) htrans
    obtain ⟨i, hi, _⟩ := (mem_encodedFoldedVertices k ell I.encode r).mp hri
    obtain ⟨q, rfl⟩ := exists_encodePresentedVertex r (hi ▸ List.get_mem _ _)
    refine ⟨encodePresentedVertex q, ⟨hri, q, rfl, ((hrel p q).mp hpi).symm⟩, ?_⟩
    rintro _ ⟨hr, a, rfl, ha⟩
    have hqa := ((hrel p q).mp hpi).symm.trans ha.symm
    exact encodedFoldedRepresentative_unique k ell I.encode hr hri
      (fun _ => (hrel q a).mpr hqa) ((hrel a q).mpr hqa.symm)

open ThreeLin.FoldedEnumerate in
theorem exists_encodePresentedVertex_of_foldedIndex (I : BundledThreeLin) (k ell : ℕ)
    (i : Fin (encodedFoldedVertices k ell I.encode).length) :
    ∃ p : PVertex I.inst k ell,
      encodePresentedVertex p = (encodedFoldedVertices k ell I.encode).get i := by
  obtain ⟨j, hj, _⟩ := (mem_encodedFoldedVertices k ell I.encode _).mp (List.get_mem _ i)
  exact exists_encodePresentedVertex _ (hj ▸ List.get_mem _ j)

open ThreeLin.FoldedEnumerate in
/-- Table positions identify the folded classes used by the weighted-game producer. -/
noncomputable def encodedFoldedVertexEquiv (I : BundledThreeLin) (k ell : ℕ)
    (hthin : I.inst.PairwiseThin) :
    Fin (encodedFoldedVertices k ell I.encode).length ≃ PClass hthin k ell := by
  classical
  let rows := encodedFoldedVertices k ell I.encode
  let hp := exists_encodePresentedVertex_of_foldedIndex I k ell
  let toClass (i : Fin rows.length) : PClass hthin k ell := PClass.mk (hp i).choose
  have hrow (i : Fin rows.length) :
      rows.get i ∈ rows ∧ ∃ p : PVertex I.inst k ell,
        encodePresentedVertex p = rows.get i ∧ PClass.mk p = toClass i :=
    ⟨List.get_mem _ _, (hp i).choose, (hp i).choose_spec, rfl⟩
  have hnd : rows.Nodup := encodedFoldedVertices_nodup k ell I.encode (by
    intro r hr
    obtain ⟨p, rfl⟩ := exists_encodePresentedVertex r hr
    exact (encodedFoldRel_encodePresentedVertex p p).mpr (PClass.mk_eq_mk_iff.mp
      (rfl : (PClass.mk p : PClass hthin k ell) = PClass.mk p)))
  refine Equiv.ofBijective toClass ⟨?_, ?_⟩
  · intro i j h
    obtain ⟨_, _, hunique⟩ := existsUnique_encodedFoldedClassRow hthin (toClass i)
    exact hnd.injective_get ((hunique _ (hrow i)).trans (hunique _ (h.symm ▸ hrow j)).symm)
  · intro c
    obtain ⟨r, ⟨hr, p, hpr, hpc⟩, _⟩ := existsUnique_encodedFoldedClassRow hthin c
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hr
    refine ⟨i, ?_⟩
    have he : encodePresentedVertex (hp i).choose = encodePresentedVertex p :=
      (hp i).choose_spec.trans (hi.trans hpr.symm)
    have hrel := (encodedFoldRel_encodePresentedVertex (hp i).choose p).mp
      (he.symm ▸ (encodedFoldRel_encodePresentedVertex p p).mpr
        (PClass.mk_eq_mk_iff.mp (rfl : (PClass.mk p : PClass hthin k ell) = PClass.mk p)))
    exact (PClass.mk_eq_mk_iff.mpr hrel).trans hpc

open ThreeLin.FoldedEnumerate in
theorem encodedFoldedVertexAt_class (I : BundledThreeLin) (k ell : ℕ)
    (hthin : I.inst.PairwiseThin) (i : Fin (encodedFoldedVertices k ell I.encode).length) :
    ∃ p : PVertex I.inst k ell,
      encodePresentedVertex p = encodedFoldedVertexAt k ell I.encode i ∧
      PClass.mk p = encodedFoldedVertexEquiv I k ell hthin i := by
  unfold encodedFoldedVertexAt
  rw [List.getD_eq_getElem _ _ i.isLt]
  unfold encodedFoldedVertexEquiv
  let hp := exists_encodePresentedVertex_of_foldedIndex I k ell i
  exact ⟨hp.choose, hp.choose_spec, rfl⟩

end UniqueGames.DKKMS.TheoremB
