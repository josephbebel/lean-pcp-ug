import UniqueGames.KMS.Encoding.FrontierEdgeColor
import UniqueGames.KMS.Encoding.FrontierCatalogue
import UniqueGames.KMS.Encoding.FrontierOutput

namespace UniqueGames.KMS.ComputationalEncoding

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

abbrev EdgeBasis := List (ℕ × List Bool)

/-- Transfer all source labels and serialize the resulting label map. -/
def frontierTransferTable (cap sourceEll targetEll : ℕ) (joint target : EdgeBasis)
    (p : SourcePayload) (header : List Bool) (source : EdgeBasis)
    (sourceColors targetColors : List (List Bool)) : Bool × List Bool :=
  let entries := (List.range (2 ^ sourceEll)).map fun i =>
    frontierTransferIndex cap targetEll joint target p header source (sourceColors.getD i []) targetColors
  let encoded := frontierIndexTableEncoding entries
  (decide (sourceColors.length = 2 ^ sourceEll) && encoded.1, encoded.2)

attribute [local irreducible] frontierTransferIndex frontierIndexTableEncoding in
theorem frontierTransferTable_computableInPolyTime (cap sourceEll targetEll : ℕ) :
    ComputableInPolyTime
      (fun x : (EdgeBasis × EdgeBasis) × ((SourcePayload × List Bool) ×
          (EdgeBasis × List (List Bool) × List (List Bool))) =>
        frontierTransferTable cap sourceEll targetEll x.1.1 x.1.2 x.2.1.1 x.2.1.2
          x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      (encPair (encPair (encList (encPair encUnary encBits)) (encList (encPair encUnary encBits)))
        (encPair (encPair (encPair encUnary (encPair encUnary encBits)) encBits)
          (encPair (encList (encPair encUnary encBits)) (encPair (encList encBits) (encList encBits)))))
      (encPair encBool encBits) := by
  let basis := encList (encPair encUnary encBits)
  let colors := encList encBits
  let payload := encPair encUnary (encPair encUnary encBits)
  let input := encPair (encPair basis basis)
    (encPair (encPair payload encBits) (encPair basis (encPair colors colors)))
  have hx := fst input encUnary
  have hi := snd input encUnary
  have hword := listGetDWithInput hx.snd'.snd'.snd'.fst' hi []
  have hentry := (frontierTransferIndex_computableInPolyTime cap targetEll).comp
    ((hx.fst'.prod (hx.snd'.fst'.prod (hx.snd'.snd'.fst'.prod hword))).prod
      hx.snd'.snd'.snd'.snd')
  have hentries := mapWithInput
    (const (encIn := input) (encOut := encList encUnary) (List.range (2 ^ sourceEll)))
    (f := fun x i => frontierTransferIndex cap targetEll x.1.1 x.1.2 x.2.1.1 x.2.1.2
      x.2.2.1 (x.2.2.2.1.getD i []) x.2.2.2.2)
    (by simpa only [Function.comp_def] using hentry)
  have hout := frontierIndexTableEncoding_computableInPolyTime.comp hentries
  have hsource := unary_eq'
    ((length_list encBits).comp (snd (encPair basis basis)
      (encPair (encPair payload encBits) (encPair basis (encPair colors colors)))).snd'.snd'.fst')
    (const (2 ^ sourceEll))
  exact (bool_and' hsource hout.fst').prod hout.snd'

theorem frontierIndexTableEncoding_eq_optional {n m : ℕ} [NeZero m]
    (entries : Fin n → Bool × ℕ) (labels : Fin n → Option (Fin m))
    (hentry : ∀ i, (if (entries i).1 then some (entries i).2 else none) = (labels i).map Fin.val) :
    let encoded := frontierIndexTableEncoding (List.ofFn entries)
    (if encoded.1 then some encoded.2 else none) =
      if ∀ i, (labels i).isSome then some (encodeFinFun (fun i => (labels i).getD 0)) else none := by
  classical
  have hv (i : Fin n) : (entries i).1 = (labels i).isSome := by
    have h := congrArg Option.isSome (hentry i)
    cases he : (entries i).1 <;> cases hl : labels i <;> simp_all
  have hall : (frontierIndexTableEncoding (List.ofFn entries)).1 = true ↔
      ∀ i, (labels i).isSome := by
    simp [frontierIndexTableEncoding, List.all_eq_true, List.mem_ofFn, hv]
  by_cases h : ∀ i, (labels i).isSome
  · have heq : entries = fun i => (true, ((labels i).getD 0).val) := by
      funext i
      have hi := h i
      cases hl : labels i with
      | none => simp [hl] at hi
      | some j =>
        have ht : (entries i).1 = true := by simpa [hl] using hv i
        have hj : (entries i).2 = j.val := by simpa [ht, hl] using hentry i
        apply Prod.ext
        · exact ht
        · simpa [hl] using hj
    simp [heq, frontierIndexTableEncoding_eq, h]
  · have hn : (frontierIndexTableEncoding (List.ofFn entries)).1 ≠ true :=
      fun ht => h (hall.mp ht)
    simp [h, hn]

open ExecutableColorEncoding ExecutableRowReduction ExecutableSourceEncoding.Raw in
theorem frontierTransferTable_eq_raw {n m cap : ℕ} (sourceEll targetEll : ℕ)
    (bits : List Bool) (header : Fin m → Bool)
    (joint target source : List (PivotRow n)) (hj : ReducedBasis joint) (hs : ReducedBasis source)
    (hcap : joint.length ≤ cap)
    (sourceColors : List (Fin source.length → Bool)) (targetColors : List (Fin target.length → Bool))
    (hsource : sourceColors.length = 2 ^ sourceEll) (htarget : targetColors.length = 2 ^ targetEll) :
    let encode := fun bs : List (PivotRow n) => bs.map (fun b => (b.1.val, List.ofFn b.2))
    let result := frontierTransferTable cap sourceEll targetEll (encode joint) (encode target)
      (n, m, bits) (List.ofFn header) (encode source) (sourceColors.map List.ofFn) (targetColors.map List.ofFn)
    let labels := fun i : Fin (2 ^ sourceEll) =>
      (rawBasisFunctionalTargetCode? joint target (sourceTableDecode (rawSourceBitsOfList n m bits))
        header source (sourceColors.get (Fin.cast hsource.symm i))).bind
          (rawBasisCodeIndexFin? (ell := targetEll) targetColors)
    (if result.1 then some result.2 else none) =
      if ∀ i, (labels i).isSome then some (encodeFinFun (fun i => (labels i).getD 0)) else none := by
  classical
  dsimp only [frontierTransferTable]
  simp only [List.length_map, hsource, decide_true, Bool.true_and]
  have hget (i : Fin (2 ^ sourceEll)) :
      (sourceColors.map List.ofFn).getD i.val [] =
        List.ofFn (sourceColors.get (Fin.cast hsource.symm i)) := by
    have hi : i.val < (sourceColors.map List.ofFn).length := by simpa [hsource] using i.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    simp only [List.getElem_map, Option.getD_some, List.get_eq_getElem, Fin.val_cast]
  have hlist : List.range (2 ^ sourceEll) = List.ofFn (fun i : Fin (2 ^ sourceEll) => i.val) := by
    apply List.ext_getElem <;> simp
  rw [hlist, List.map_ofFn]
  apply frontierIndexTableEncoding_eq_optional
  intro i
  simp only [Function.comp_def, hget]
  exact frontierTransferIndex_eq_raw targetEll bits header joint target source hj hs hcap _ targetColors htarget

theorem frontierTransferTable_counts {cap sourceEll targetEll : ℕ} {joint target : EdgeBasis}
    {p : SourcePayload} {header : List Bool} {source : EdgeBasis}
    {sourceColors targetColors : List (List Bool)}
    (h : (frontierTransferTable cap sourceEll targetEll joint target p header source
      sourceColors targetColors).1 = true) :
    sourceColors.length = 2 ^ sourceEll ∧ targetColors.length = 2 ^ targetEll := by
  simp only [frontierTransferTable, frontierIndexTableEncoding, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, List.mem_map] at h
  have hz : 0 ∈ List.range (2 ^ sourceEll) := List.mem_range.mpr (by positivity)
  have hv := h.2 _ ⟨0, hz, rfl⟩
  simp only [frontierTransferIndex, frontierColorIndex, Bool.and_eq_true, decide_eq_true_eq] at hv
  exact ⟨h.1, hv.2.1⟩

/-- Produce the serialized 1-to-1 label map from a pair of catalogue codes. -/
def frontierOneToOneTable (ell k : ℕ) (p : SourcePayload)
    (left right : List Bool × List Bool) : Bool × List Bool :=
  let cap := 2 ^ (3 * k) + k
  let source := frontierBlockBasis k p left left.1
  let target := frontierBlockBasis k p right right.1
  let joint := frontierBlockBasis k p left right.1
  frontierTransferTable cap ell ell joint target p right.1 source
    (frontierSideColors cap source p left.1) (frontierSideColors cap target p right.1)

attribute [local irreducible] frontierBlockBasis frontierSideColors frontierTransferTable in
theorem frontierOneToOneTable_computableInPolyTime (ell k : ℕ) :
    ComputableInPolyTime
      (fun x : (SourcePayload × (List Bool × List Bool)) × (List Bool × List Bool) =>
        frontierOneToOneTable ell k x.1.1 x.1.2 x.2)
      (encPair (encPair (encPair encUnary (encPair encUnary encBits)) (encPair encBits encBits))
        (encPair encBits encBits)) (encPair encBool encBits) := by
  let payload := encPair encUnary (encPair encUnary encBits)
  let code := encPair encBits encBits
  let cap := 2 ^ (3 * k) + k
  have hx := fst (encPair payload code) code
  have hp := hx.fst'
  have hl := hx.snd'
  have hr := snd (encPair payload code) code
  have hsource := (frontierBlockBasis_computableInPolyTime k).comp (hx.prod hl.fst')
  have htarget := (frontierBlockBasis_computableInPolyTime k).comp ((hp.prod hr).prod hr.fst')
  have hjoint := (frontierBlockBasis_computableInPolyTime k).comp (hx.prod hr.fst')
  have hsc := (frontierSideColors_computableInPolyTime cap).comp ((hsource.prod hp).prod hl.fst')
  have htc := (frontierSideColors_computableInPolyTime cap).comp ((htarget.prod hp).prod hr.fst')
  exact (frontierTransferTable_computableInPolyTime cap ell ell).comp
    ((hjoint.prod htarget).prod ((hp.prod hr.fst').prod (hsource.prod (hsc.prod htc))))

open ExecutableCandidateEnumeration ExecutableColorEncoding ExecutableRowReduction
  ExecutableSourceEncoding.Raw in
theorem frontierOneToOneTable_eq_raw (ell k n m : ℕ) (bits : List Bool)
    (left right : RawCandidateCode m k)
    (hl : rawHeaderCardValid? k left.1 = true) (hr : rawHeaderCardValid? k right.1 = true)
    (hsource : (rawBlockSpanSideColorCodesDirect
      (sourceTableDecode (rawSourceBitsOfList n m bits)) left.1 left.2).length = 2 ^ ell)
    (htarget : (rawBlockSpanSideColorCodesDirect
      (sourceTableDecode (rawSourceBitsOfList n m bits)) right.1 right.2).length = 2 ^ ell) :
    let result := frontierOneToOneTable ell k (n, m, bits)
      (List.ofFn left.1, List.ofFn left.2) (List.ofFn right.1, List.ofFn right.2)
    (if result.1 then some result.2 else none) =
      (rawOneToOneColorIndexTableDirect? (ell := ell)
        (sourceTableDecode (rawSourceBitsOfList n m bits)) left.1 right.1 left.2 right.2).map
        encodeFinFun := by
  classical
  let T := sourceTableDecode (rawSourceBitsOfList n m bits)
  let source := rawBlockSpanBasisRowsDirect T left.1 left.2 left.1
  let target := rawBlockSpanBasisRowsDirect T right.1 right.2 right.1
  let joint := rawBlockSpanBasisRowsDirect T left.1 left.2 right.1
  have hs : ReducedBasis source := reducedBasis_reduceRows _
  have ht : ReducedBasis target := reducedBasis_reduceRows _
  have hj : ReducedBasis joint := reducedBasis_reduceRows _
  dsimp only [frontierOneToOneTable, Prod.fst, Prod.snd]
  rw [frontierBlockBasis_eq_raw k n m bits left left.1,
    frontierBlockBasis_eq_raw k n m bits right right.1,
    frontierBlockBasis_eq_raw k n m bits left right.1,
    frontierSideColors_eq_raw n m _ bits left.1 source hs
      (rawBlockBasis_length_le_cap T left left.1 hl),
    frontierSideColors_eq_raw n m _ bits right.1 target ht
      (rawBlockBasis_length_le_cap T right right.1 hr)]
  erw [frontierTransferTable_eq_raw ell ell bits right.1 joint target source hj hs
    (rawBlockBasis_length_le_cap T left right.1 hr) _ _ hsource htarget]
  have hentry (i : Fin (2 ^ ell)) :
      rawOneToOneColorIndexDirect? T left.1 right.1 left.2 right.2 i =
        (rawBasisFunctionalTargetCode? joint target T right.1 source
          ((rawBlockSpanSideColorCodesDirect T left.1 left.2).get
            (Fin.cast hsource.symm i))).bind
          (rawBasisCodeIndexFin? (ell := ell) (rawBlockSpanSideColorCodesDirect T right.1 right.2)) := by
    have hc : (rawBlockSpanSideColorCodesDirect T left.1 left.2).length = 2 ^ ell := hsource
    simp only [rawOneToOneColorIndexDirect?, rawBlockSpanSideColorCodeAtDirect?, dite_eq_left hc]
    rfl
  dsimp only [T] at hentry
  unfold rawOneToOneColorIndexTableDirect?
  simp only [hentry, List.all_eq_true, finList_mem, true_implies]
  split <;> rfl

/-- Enumerate the colors satisfying the equation restrictions of both endpoints. -/
def frontierCommonColors (cap : ℕ) (basis : EdgeBasis) (p : SourcePayload)
    (headers : List Bool × List Bool) : List (List Bool) :=
  (frontierSideColors cap basis p headers.1).filter (frontierSideColorValid basis p headers.2)

theorem frontierCommonColors_computableInPolyTime (cap : ℕ) :
    ComputableInPolyTime (fun x : (EdgeBasis × SourcePayload) × (List Bool × List Bool) =>
      frontierCommonColors cap x.1.1 x.1.2 x.2)
      (encPair (encPair (encList (encPair encUnary encBits))
        (encPair encUnary (encPair encUnary encBits))) (encPair encBits encBits))
      (encList encBits) := by
  let context := encPair (encList (encPair encUnary encBits))
    (encPair encUnary (encPair encUnary encBits))
  let headers := encPair encBits encBits
  let input := encPair context headers
  have hcontext := fst context headers
  have hheaders := snd context headers
  have hleft := (frontierSideColors_computableInPolyTime cap).comp (hcontext.prod hheaders.fst')
  have hx := fst input encBits
  have ht := frontierSideColorValid_computableInPolyTime.comp
    (hx.fst'.prod (hx.snd'.snd'.prod (snd input encBits)))
  exact filterWithInput hleft
    (test := fun x c => frontierSideColorValid x.1.1 x.1.2 x.2.2 c)
    (by simpa only [Function.comp_def] using ht)

open ExecutableColorEncoding ExecutableRowReduction ExecutableSourceEncoding.Raw in
theorem frontierCommonColors_eq_raw {n m cap : ℕ} (bits : List Bool)
    (left right : Fin m → Bool) (basis : List (PivotRow n))
    (hb : ReducedBasis basis) (hc : basis.length ≤ cap) :
    frontierCommonColors cap (basis.map (fun b => (b.1.val, List.ofFn b.2))) (n, m, bits)
      (List.ofFn left, List.ofFn right) =
      ((rawBasisCoefficientCodes basis).filter
        (rawBasisCommonSideRestrictionCheck? basis
          (sourceTableDecode (rawSourceBitsOfList n m bits)) left right)).map List.ofFn := by
  rw [frontierCommonColors, frontierSideColors_eq_raw n m cap bits left basis hb hc,
    List.filter_map, List.filter_filter]
  simp only [Function.comp_def, frontierSideColorValid_eq_raw n m bits right basis hb,
    Bool.and_comm]
  rfl

/-- Produce the two serialized projections to the common alphabet of a 2-to-2 edge. -/
def frontierTwoToTwoTables (ell k : ℕ) (p : SourcePayload)
    (left right : List Bool × List Bool) : (Bool × List Bool) × (Bool × List Bool) :=
  let cap := 2 ^ (3 * k) + k
  let lb := frontierBlockBasis k p left left.1
  let rb := frontierBlockBasis k p right right.1
  let lj := frontierBlockBasis k p left right.1
  let rj := frontierBlockBasis k p right left.1
  let common := frontierIntersectionBasis cap p.1 lj rj
  let colors := frontierCommonColors (2 ^ cap) common p (left.1, right.1)
  (frontierTransferTable cap ell (ell - 1) lj common p right.1 lb
    (frontierSideColors cap lb p left.1) colors,
   frontierTransferTable cap ell (ell - 1) rj common p left.1 rb
    (frontierSideColors cap rb p right.1) colors)

attribute [local irreducible] frontierBlockBasis frontierIntersectionBasis frontierCommonColors
  frontierSideColors frontierTransferTable in
theorem frontierTwoToTwoTables_computableInPolyTime (ell k : ℕ) :
    ComputableInPolyTime
      (fun x : (SourcePayload × (List Bool × List Bool)) × (List Bool × List Bool) =>
        frontierTwoToTwoTables ell k x.1.1 x.1.2 x.2)
      (encPair (encPair (encPair encUnary (encPair encUnary encBits)) (encPair encBits encBits))
        (encPair encBits encBits)) (encPair (encPair encBool encBits) (encPair encBool encBits)) := by
  let payload := encPair encUnary (encPair encUnary encBits)
  let code := encPair encBits encBits
  let cap := 2 ^ (3 * k) + k
  have hx := fst (encPair payload code) code
  have hp := hx.fst'
  have hl := hx.snd'.fst'
  have hr := snd (encPair payload code) code
  have lb := (frontierBlockBasis_computableInPolyTime k).comp (hx.prod hl)
  have rb := (frontierBlockBasis_computableInPolyTime k).comp ((hp.prod hr).prod hr.fst')
  have lj := (frontierBlockBasis_computableInPolyTime k).comp (hx.prod hr.fst')
  have rj := (frontierBlockBasis_computableInPolyTime k).comp ((hp.prod hr).prod hl)
  have common := (frontierIntersectionBasis_computableInPolyTime cap).comp (hp.fst'.prod (lj.prod rj))
  have colors := (frontierCommonColors_computableInPolyTime (2 ^ cap)).comp
    ((common.prod hp).prod (hl.prod hr.fst'))
  have lc := (frontierSideColors_computableInPolyTime cap).comp ((lb.prod hp).prod hl)
  have rc := (frontierSideColors_computableInPolyTime cap).comp ((rb.prod hp).prod hr.fst')
  have transfer := frontierTransferTable_computableInPolyTime cap ell (ell - 1)
  exact (transfer.comp ((lj.prod common).prod ((hp.prod hr.fst').prod (lb.prod (lc.prod colors))))).prod
    (transfer.comp ((rj.prod common).prod ((hp.prod hl).prod (rb.prod (rc.prod colors)))))

open ExecutableCandidateEnumeration ExecutableColorEncoding ExecutableRowReduction
  ExecutableSourceEncoding.Raw in
theorem frontierTwoToTwoTables_eq_raw (ell k n m : ℕ) (bits : List Bool)
    (left right : RawCandidateCode m k)
    (hl : rawHeaderCardValid? k left.1 = true) (hr : rawHeaderCardValid? k right.1 = true)
    (hleft : (rawBlockSpanSideColorCodesDirect
      (sourceTableDecode (rawSourceBitsOfList n m bits)) left.1 left.2).length = 2 ^ ell)
    (hright : (rawBlockSpanSideColorCodesDirect
      (sourceTableDecode (rawSourceBitsOfList n m bits)) right.1 right.2).length = 2 ^ ell)
    (hcommon : (rawTwoToTwoCommonSideColorCodesDirect
      (sourceTableDecode (rawSourceBitsOfList n m bits)) left.1 right.1 left.2 right.2).length =
        2 ^ (ell - 1)) :
    let T := sourceTableDecode (rawSourceBitsOfList n m bits)
    let result := frontierTwoToTwoTables ell k (n, m, bits)
      (List.ofFn left.1, List.ofFn left.2) (List.ofFn right.1, List.ofFn right.2)
    ((if result.1.1 then some result.1.2 else none) =
      (rawTwoToTwoCommonSideColorIndexLeftTableDirect? (ell := ell)
        T left.1 right.1 left.2 right.2).map encodeFinFun) ∧
    ((if result.2.1 then some result.2.2 else none) =
      (rawTwoToTwoCommonSideColorIndexRightTableDirect? (ell := ell)
        T left.1 right.1 left.2 right.2).map encodeFinFun) := by
  classical
  let T := sourceTableDecode (rawSourceBitsOfList n m bits)
  let lb := rawBlockSpanBasisRowsDirect T left.1 left.2 left.1
  let rb := rawBlockSpanBasisRowsDirect T right.1 right.2 right.1
  let lj := rawBlockSpanBasisRowsDirect T left.1 left.2 right.1
  let rj := rawBlockSpanBasisRowsDirect T right.1 right.2 left.1
  let common := rawBasisIntersectionBasis lj rj
  let colors := rawTwoToTwoCommonSideColorCodesDirect T left.1 right.1 left.2 right.2
  have hlb : ReducedBasis lb := reducedBasis_reduceRows _
  have hrb : ReducedBasis rb := reducedBasis_reduceRows _
  have hlj : ReducedBasis lj := reducedBasis_reduceRows _
  have hrj : ReducedBasis rj := reducedBasis_reduceRows _
  have hcb : ReducedBasis common := reducedBasis_reduceRows _
  have hljCap := rawBlockBasis_length_le_cap T left right.1 hr
  have hrjCap := rawBlockBasis_length_le_cap T right left.1 hl
  have hleftCount : (rawBlockSpanSideColorCodesDirect T left.1 left.2).length = 2 ^ ell := hleft
  have hrightCount : (rawBlockSpanSideColorCodesDirect T right.1 right.2).length = 2 ^ ell := hright
  have hcolorCount : colors.length = 2 ^ (ell - 1) := hcommon
  dsimp only [frontierTwoToTwoTables, Prod.fst, Prod.snd]
  rw [frontierBlockBasis_eq_raw k n m bits left left.1,
    frontierBlockBasis_eq_raw k n m bits right right.1,
    frontierBlockBasis_eq_raw k n m bits left right.1,
    frontierBlockBasis_eq_raw k n m bits right left.1]
  erw [frontierIntersectionBasis_eq_raw lj rj hljCap hrj]
  rw [frontierSideColors_eq_raw n m _ bits left.1 lb hlb
      (rawBlockBasis_length_le_cap T left left.1 hl),
    frontierSideColors_eq_raw n m _ bits right.1 rb hrb
      (rawBlockBasis_length_le_cap T right right.1 hr),
    frontierCommonColors_eq_raw bits left.1 right.1 common hcb
      (rawBasisIntersectionBasis_length_le lj rj hljCap)]
  constructor
  · erw [frontierTransferTable_eq_raw ell (ell - 1) bits right.1 lj common lb hlj hlb
      hljCap _ colors hleft hcolorCount]
    have hentry (i : Fin (2 ^ ell)) :
        rawTwoToTwoCommonSideColorIndexLeftDirect? T left.1 right.1 left.2 right.2 i =
          (rawBasisFunctionalTargetCode? lj common T right.1 lb
            ((rawBlockSpanSideColorCodesDirect T left.1 left.2).get
              (Fin.cast hleftCount.symm i))).bind
            (rawBasisCodeIndexFin? (ell := ell - 1) colors) := by
      simp only [rawTwoToTwoCommonSideColorIndexLeftDirect?, rawBlockSpanSideColorCodeAtDirect?,
        dite_eq_left hleftCount]
      rfl
    dsimp only [T] at hentry
    unfold rawTwoToTwoCommonSideColorIndexLeftTableDirect?
    simp only [hentry, List.all_eq_true, finList_mem, true_implies]
    split <;> rfl
  · erw [frontierTransferTable_eq_raw ell (ell - 1) bits left.1 rj common rb hrj hrb
      hrjCap _ colors hright hcolorCount]
    have hentry (i : Fin (2 ^ ell)) :
        rawTwoToTwoCommonSideColorIndexRightDirect? T left.1 right.1 left.2 right.2 i =
          (rawBasisFunctionalTargetCode? rj common T left.1 rb
            ((rawBlockSpanSideColorCodesDirect T right.1 right.2).get
              (Fin.cast hrightCount.symm i))).bind
            (rawBasisCodeIndexFin? (ell := ell - 1) colors) := by
      simp only [rawTwoToTwoCommonSideColorIndexRightDirect?, rawBlockSpanSideColorCodeAtDirect?,
        dite_eq_left hrightCount]
      rfl
    dsimp only [T] at hentry
    unfold rawTwoToTwoCommonSideColorIndexRightTableDirect?
    simp only [hentry, List.all_eq_true, finList_mem, true_implies]
    split <;> rfl

open ExecutableCandidateEnumeration ExecutableColorEncoding ExecutableRowReduction
  ExecutableSourceEncoding.Raw in
theorem frontierBlockSideColors_eq_raw (k n m : ℕ) (bits : List Bool)
    (code : RawCandidateCode m k) (hc : rawHeaderCardValid? k code.1 = true) :
    let T := sourceTableDecode (rawSourceBitsOfList n m bits)
    let p := (n, m, bits)
    let header := List.ofFn code.1
    frontierSideColors (2 ^ (3 * k) + k)
      (frontierBlockBasis k p (header, List.ofFn code.2) header) p header =
      (rawBlockSpanSideColorCodesDirect T code.1 code.2).map List.ofFn := by
  dsimp only
  rw [frontierBlockBasis_eq_raw]
  exact frontierSideColors_eq_raw _ _ _ _ _ _ (reducedBasis_reduceRows _)
    (rawBlockBasis_length_le_cap _ _ _ hc)

open ExecutableCandidateEnumeration ExecutableColorEncoding ExecutableRowReduction
  ExecutableSourceEncoding.Raw in
theorem frontierPairCommonColors_eq_raw (k n m : ℕ) (bits : List Bool)
    (left right : RawCandidateCode m k)
    (hr : rawHeaderCardValid? k right.1 = true) :
    let T := sourceTableDecode (rawSourceBitsOfList n m bits)
    let p := (n, m, bits)
    let l := (List.ofFn left.1, List.ofFn left.2)
    let r := (List.ofFn right.1, List.ofFn right.2)
    let cap := 2 ^ (3 * k) + k
    let basis := frontierIntersectionBasis cap n (frontierBlockBasis k p l r.1)
      (frontierBlockBasis k p r l.1)
    frontierCommonColors (2 ^ cap) basis p (l.1, r.1) =
      (rawTwoToTwoCommonSideColorCodesDirect T left.1 right.1 left.2 right.2).map List.ofFn := by
  dsimp only [Prod.fst]
  rw [frontierBlockBasis_eq_raw, frontierBlockBasis_eq_raw]
  have hleft := rawBlockBasis_length_le_cap
    (sourceTableDecode (rawSourceBitsOfList n m bits)) left right.1 hr
  erw [frontierIntersectionBasis_eq_raw _ _ hleft (reducedBasis_reduceRows _)]
  exact frontierCommonColors_eq_raw bits left.1 right.1 _ (reducedBasis_reduceRows _)
    (rawBasisIntersectionBasis_length_le _ _ hleft)

open ExecutableCandidateEnumeration ExecutableColorEncoding ExecutableSourceEncoding.Raw in
theorem frontierOneToOneTable_counts (ell k n m : ℕ) (bits : List Bool)
    (left right : RawCandidateCode m k)
    (hl : rawHeaderCardValid? k left.1 = true) (hr : rawHeaderCardValid? k right.1 = true)
    (h : (frontierOneToOneTable ell k (n, m, bits) (List.ofFn left.1, List.ofFn left.2)
      (List.ofFn right.1, List.ofFn right.2)).1 = true) :
    let T := sourceTableDecode (rawSourceBitsOfList n m bits)
    (rawBlockSpanSideColorCodesDirect T left.1 left.2).length = 2 ^ ell ∧
      (rawBlockSpanSideColorCodesDirect T right.1 right.2).length = 2 ^ ell := by
  dsimp only [frontierOneToOneTable, Prod.fst] at h
  have hc := frontierTransferTable_counts h
  rw [frontierBlockSideColors_eq_raw k n m bits left hl,
    frontierBlockSideColors_eq_raw k n m bits right hr, List.length_map, List.length_map] at hc
  exact hc

open ExecutableCandidateEnumeration ExecutableColorEncoding ExecutableSourceEncoding.Raw in
theorem frontierTwoToTwoTables_counts (ell k n m : ℕ) (bits : List Bool)
    (left right : RawCandidateCode m k)
    (hl : rawHeaderCardValid? k left.1 = true) (hr : rawHeaderCardValid? k right.1 = true)
    (h : let tables := frontierTwoToTwoTables ell k (n, m, bits) (List.ofFn left.1, List.ofFn left.2)
          (List.ofFn right.1, List.ofFn right.2)
      tables.1.1 && tables.2.1) :
    let T := sourceTableDecode (rawSourceBitsOfList n m bits)
    (rawBlockSpanSideColorCodesDirect T left.1 left.2).length = 2 ^ ell ∧
      (rawBlockSpanSideColorCodesDirect T right.1 right.2).length = 2 ^ ell ∧
      (rawTwoToTwoCommonSideColorCodesDirect T left.1 right.1 left.2 right.2).length =
        2 ^ (ell - 1) := by
  dsimp only [frontierTwoToTwoTables, Prod.fst, Prod.snd] at h
  rw [Bool.and_eq_true] at h
  have hleft := frontierTransferTable_counts h.1
  have hright := frontierTransferTable_counts h.2
  rw [frontierBlockSideColors_eq_raw k n m bits left hl,
    frontierPairCommonColors_eq_raw k n m bits left right hr,
    List.length_map, List.length_map] at hleft
  rw [frontierBlockSideColors_eq_raw k n m bits right hr, List.length_map] at hright
  exact ⟨hleft.1, hright.1, hleft.2⟩

open UniqueGames.DKKMS in
/-- Serialize the constraint on an ordered pair of candidate codes. -/
def frontierConstraintBits (ell k : ℕ) (p : SourcePayload)
    (left right : List Bool × List Bool) : List Bool :=
  let absent := wirePair [] []
  if frontierLegitimateHeader k p left.1 && frontierLocalSpanValid ell k p left.1 left.2 &&
      frontierLegitimateHeader k p right.1 && frontierLocalSpanValid ell k p right.1 right.2 then
    if left = right then wirePair [true] (encodeFinFun (fun i : Fin (2 ^ ell) => i))
    else if frontierEdgeRank k 0 p left right then
      let table := frontierOneToOneTable ell k p left right
      if table.1 then wirePair [true] table.2 else absent
    else if frontierEdgeRank k 1 p left right then
      let tables := frontierTwoToTwoTables ell k p left right
      if tables.1.1 && tables.2.1 then wirePair [true, true] (wirePair tables.1.2 tables.2.2)
      else absent
    else absent
  else absent

open UniqueGames.DKKMS in
attribute [local irreducible] frontierLegitimateHeader frontierLocalSpanValid frontierEdgeRank
  frontierOneToOneTable frontierTwoToTwoTables in
theorem frontierConstraintBits_computableInPolyTime (ell k : ℕ) :
    ComputableInPolyTime
      (fun x : (SourcePayload × (List Bool × List Bool)) × (List Bool × List Bool) =>
        frontierConstraintBits ell k x.1.1 x.1.2 x.2)
      (encPair (encPair (encPair encUnary (encPair encUnary encBits)) (encPair encBits encBits))
        (encPair encBits encBits)) encBits := by
  let payload := encPair encUnary (encPair encUnary encBits)
  let code := encPair encBits encBits
  let input := encPair (encPair payload code) code
  have hx := fst (encPair payload code) code
  have hp := hx.fst'
  have hl := hx.snd'
  have hr := snd (encPair payload code) code
  have header := frontierLegitimateHeader_computableInPolyTime k
  have valid := frontierLocalSpanValid_computableInPolyTime ell k
  have hv := bool_and' (bool_and' (bool_and' (header.comp (hp.prod hl.fst'))
    (valid.comp ((hp.prod hl.fst').prod hl.snd'))) (header.comp (hp.prod hr.fst')))
    (valid.comp ((hp.prod hr.fst').prod hr.snd'))
  have heq := decide_eq' hl hr
  have one := frontierOneToOneTable_computableInPolyTime ell k
  have two := frontierTwoToTwoTables_computableInPolyTime ell k
  have pack := wirePair_computableInPolyTime
  have absent := const (encIn := input) (encOut := encBits) (wirePair [] [])
  have h1 := one.fst'.ite (pack.comp ((const [true]).prod one.snd')) absent
  have h2 := (bool_and' two.fst'.fst' two.snd'.fst').ite
    (pack.comp ((const [true, true]).prod (pack.comp (two.fst'.snd'.prod two.snd'.snd')))) absent
  have hout := hv.ite (heq.ite (const (wirePair [true] (encodeFinFun (fun i : Fin (2 ^ ell) => i))))
    ((frontierEdgeRank_computableInPolyTime k 0).ite h1
      ((frontierEdgeRank_computableInPolyTime k 1).ite h2 absent))) absent
  apply hout.of_enc_eq
  intro x
  simp only [frontierConstraintBits, Function.comp_def, decide_eq_true_eq]

open UniqueGames.DKKMS in
theorem frontierTwoToTwoBlob_eq {a b : Bool × List Bool} {n m : ℕ}
    {l r : Option (Fin n → Fin m)}
    (hl : (if a.1 then some a.2 else none) = l.map encodeFinFun)
    (hr : (if b.1 then some b.2 else none) = r.map encodeFinFun) :
    (if a.1 && b.1 then wirePair [true, true] (wirePair a.2 b.2) else wirePair [] []) =
      match l, r with
      | some f, some g => wirePair [true, true] (wirePair (encodeFinFun f) (encodeFinFun g))
      | _, _ => wirePair [] [] := by
  rcases a with ⟨af, ab⟩
  rcases b with ⟨bf, bb⟩
  cases af <;> cases bf <;> cases l <;> cases r <;> simp at hl hr <;> simp_all

open UniqueGames.DKKMS ExecutableCandidateEnumeration ExecutableColorEncoding
  ExecutableSourceEncoding.Raw in
attribute [local irreducible] frontierOneToOneTable frontierTwoToTwoTables in
theorem frontierConstraintBits_eq_raw (ell k n m : ℕ) (bits : List Bool)
    (left right : RawCandidateCode m k) :
    let T := sourceTableDecode (rawSourceBitsOfList n m bits)
    frontierConstraintBits ell k (n, m, bits)
      (List.ofFn left.1, List.ofFn left.2) (List.ofFn right.1, List.ofFn right.2) =
      match rawCandidateConstraintMapsFromDirectScan? (ell := ell) T left right with
      | none => wirePair [] []
      | some (.inl f) => wirePair [true] (encodeFinFun f)
      | some (.inr (f, g)) => wirePair [true, true] (wirePair (encodeFinFun f) (encodeFinFun g)) := by
  dsimp only [frontierConstraintBits, Prod.fst, Prod.snd]
  rw [(frontierEdgeRank_eq_raw k n m bits left right).1,
    (frontierEdgeRank_eq_raw k n m bits left right).2,
    frontierLegitimateHeader_eq_raw, frontierLegitimateHeader_eq_raw,
    frontierLocalSpanValid_eq_raw, frontierLocalSpanValid_eq_raw]
  set T := sourceTableDecode (rawSourceBitsOfList n m bits)
  have heq : (List.ofFn left.1, List.ofFn left.2) = (List.ofFn right.1, List.ofFn right.2) ↔
      left = right := by
    rw [Prod.mk.injEq]
    exact ⟨fun h => Prod.ext (List.ofFn_injective h.1) (List.ofFn_injective h.2),
      fun h => by rw [h]; exact ⟨rfl, rfl⟩⟩
  unfold rawCandidateConstraintMapsFromDirectScan?
  simp only [dite_eq_ite]
  simp only [heq, rawCandidatePairCodeEq?_eq_true_iff]
  by_cases hl : rawLegitimateHeader? T k left.1 = true
  · by_cases hlv : rawLocalBlockSpanValidDirect? (ell := ell) T left.1 left.2 = true
    · by_cases hr : rawLegitimateHeader? T k right.1 = true
      · by_cases hrv : rawLocalBlockSpanValidDirect? (ell := ell) T right.1 right.2 = true
        · have hlc : rawHeaderCardValid? k left.1 = true := by
            simp only [rawLegitimateHeader?, Bool.and_eq_true] at hl
            tauto
          have hrc : rawHeaderCardValid? k right.1 = true := by
            simp only [rawLegitimateHeader?, Bool.and_eq_true] at hr
            tauto
          simp only [Bool.and_eq_true, hl, hlv, hr, hrv, true_and, if_true, dite_eq_left True.intro]
          by_cases hd : left = right
          · simp [hd]
          · simp only [hd, if_false, dite_eq_right hd]
            by_cases h1 : rawOneToOneRankTestDirect? T left.1 left.2 right.1 right.2 = true
            · have hf := (frontierEdgeRank_eq_raw k n m bits left right).1.trans h1
              simp only [frontierEdgeRank, Bool.and_eq_true, decide_eq_true_eq,
                frontierLocalSupport_eq_raw, List.length_map] at hf
              obtain ⟨⟨⟨hs, ht⟩, _⟩, _⟩ := hf
              simp only [h1, if_true, dite_eq_left True.intro, hs, ht]
              split
              · rename_i hv
                obtain ⟨hc, hd⟩ := frontierOneToOneTable_counts ell k n m bits left right hlc hrc hv
                have he := frontierOneToOneTable_eq_raw ell k n m bits left right hlc hrc hc hd
                dsimp only [T] at *
                cases hraw : rawOneToOneColorIndexTableDirect? (ell := ell)
                  (sourceTableDecode (rawSourceBitsOfList n m bits)) left.1 right.1 left.2 right.2 <;>
                  simp [hc, hd, hv, hraw] at he ⊢ <;> simp [he]
              · rename_i hv
                by_cases hc : (rawBlockSpanSideColorCodesDirect T left.1 left.2).length = 2 ^ ell
                · by_cases hd : (rawBlockSpanSideColorCodesDirect T right.1 right.2).length = 2 ^ ell
                  · have he := frontierOneToOneTable_eq_raw ell k n m bits left right hlc hrc hc hd
                    dsimp only [T] at *
                    cases hraw : rawOneToOneColorIndexTableDirect? (ell := ell)
                      (sourceTableDecode (rawSourceBitsOfList n m bits)) left.1 right.1 left.2 right.2 <;>
                      simp [hc, hd, hv, hraw] at he ⊢
                  · simp [hc, hd]
                · simp [hc]
            · simp only [h1, if_false, dite_eq_right h1]
              by_cases h2 : rawTwoToTwoRankTestDirect? T left.1 left.2 right.1 right.2 = true
              · have hf := (frontierEdgeRank_eq_raw k n m bits left right).2.trans h2
                simp only [frontierEdgeRank, Bool.and_eq_true, decide_eq_true_eq,
                  frontierLocalSupport_eq_raw, List.length_map] at hf
                obtain ⟨⟨⟨hs, ht⟩, _⟩, _⟩ := hf
                simp only [h2, if_true, dite_eq_left True.intro, hs, ht]
                by_cases hc : (rawBlockSpanSideColorCodesDirect T left.1 left.2).length = 2 ^ ell
                · by_cases hd : (rawBlockSpanSideColorCodesDirect T right.1 right.2).length = 2 ^ ell
                  · by_cases he : (rawTwoToTwoCommonSideColorCodesDirect T left.1 right.1
                        left.2 right.2).length = 2 ^ (ell - 1)
                    · obtain ⟨hle, hre⟩ :=
                        frontierTwoToTwoTables_eq_raw ell k n m bits left right hlc hrc hc hd he
                      have hs' : (rawLocalSupportList T left.1).length = 3 * k := hs
                      have ht' : (rawLocalSupportList T right.1).length = 3 * k := ht
                      simp only [Bool.false_eq_true, ite_false, hs', ht', hc, hd, he, ite_true]
                      have hb := frontierTwoToTwoBlob_eq hle hre
                      simp only [Bool.and_eq_true] at hb
                      erw [hb]
                      clear hb
                      generalize rawTwoToTwoCommonSideColorIndexLeftTableDirect? (ell := ell)
                        T left.1 right.1 left.2 right.2 = l at hle hre ⊢
                      generalize rawTwoToTwoCommonSideColorIndexRightTableDirect? (ell := ell)
                        T left.1 right.1 left.2 right.2 = r at hle hre ⊢
                      cases l <;> cases r <;> rfl
                    · have hn := fun h => he (frontierTwoToTwoTables_counts
                        ell k n m bits left right hlc hrc h).2.2
                      simp only [Bool.and_eq_true] at hn
                      simp [hc, hd, he]
                      exact fun hL hR => (hn ⟨hL, hR⟩).elim
                  · have hn := fun h => hd (frontierTwoToTwoTables_counts
                      ell k n m bits left right hlc hrc h).2.1
                    simp only [Bool.and_eq_true] at hn
                    simp [hc, hd]
                    exact fun hL hR => (hn ⟨hL, hR⟩).elim
                · have hn := fun h => hc (frontierTwoToTwoTables_counts
                    ell k n m bits left right hlc hrc h).1
                  simp only [Bool.and_eq_true] at hn
                  simp [hc]
                  exact fun hL hR => (hn ⟨hL, hR⟩).elim
              · simp [h2]
        · simp [hl, hlv, hr, hrv]
      · simp [hl, hlv, hr]
    · simp [hl, hlv]
  · simp [hl]

/-- Serialize the complete normalized catalogue and its constraints. -/
def frontierGameEncoding (ell k : ℕ) (p : SourcePayload) : List Bool :=
  let catalogue := frontierCatalogue ell k p
  frontierCatalogueEncoding ell catalogue.length
    (frontierEdgeTable catalogue.length fun u v =>
      frontierConstraintBits ell k p (catalogue.getD u ([], [])) (catalogue.getD v ([], [])))

attribute [local irreducible] frontierCatalogue frontierConstraintBits in
theorem frontierGameEncoding_computableInPolyTime (ell k : ℕ) :
    ComputableInPolyTime (frontierGameEncoding ell k)
      (encPair encUnary (encPair encUnary encBits)) encBits := by
  let input := encPair encUnary (encPair encUnary encBits)
  let code := encPair encBits encBits
  have hcat := frontierCatalogue_computableInPolyTime ell k
  have hn := (length_list code).comp hcat
  have hp := fst (encPair input encUnary) encUnary
  have hsource := hp.fst'
  have hu := listGetDWithInput (hcat.comp hsource) hp.snd' ([], [])
  have hv := listGetDWithInput (hcat.comp hsource) (snd (encPair input encUnary) encUnary) ([], [])
  have hb := (frontierConstraintBits_computableInPolyTime ell k).comp ((hsource.prod hu).prod hv)
  have hedges := frontierEdgeTable_computableInPolyTime hn
    (edge := fun p u v => frontierConstraintBits ell k p
      ((frontierCatalogue ell k p).getD u ([], [])) ((frontierCatalogue ell k p).getD v ([], [])))
    (by simpa only [Function.comp_def] using hb)
  exact frontierCatalogueEncoding_computableInPolyTime ell hn hedges

open ExecutableSourceEncoding.Raw in
theorem frontierGameEncoding_eq_raw (ell k n m : ℕ) (bits : List Bool) :
    frontierGameEncoding ell k (n, m, bits) =
      rawCanonicalDataEncoding (ell := ell) (k := k)
        (sourceTableDecode (rawSourceBitsOfList n m bits)) := by
  let T := sourceTableDecode (rawSourceBitsOfList n m bits)
  let catalogue := rawCandidateCanonicalCodeDataCatalogue (ell := ell) (k := k) T
  let encode : RawCanonicalCode m k → List Bool × List Bool :=
    fun p => (List.ofFn p.1, List.ofFn p.2)
  have hget (u : Fin catalogue.length) :
      (catalogue.map encode).getD u.val ([], []) = encode (catalogue.get u) := by
    have hu : u.val < (catalogue.map encode).length := by simp
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu]
    simp only [List.getElem_map, Option.getD_some, List.get_eq_getElem]
  unfold frontierGameEncoding
  rw [frontierCatalogue_eq_raw]
  change frontierCatalogueEncoding ell (catalogue.map encode).length _ = _
  simp only [List.length_map]
  rw [frontierEdgeTable_eq_raw T catalogue]
  · rfl
  · intro u v
    rw [hget u, hget v]
    exact frontierConstraintBits_eq_raw ell k n m bits (catalogue.get u) (catalogue.get v)

end UniqueGames.KMS.ComputationalEncoding
