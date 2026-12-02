import UniqueGames.KMS.Encoding.FrontierLocalSupport
import UniqueGames.KMS.Encoding.Color

namespace UniqueGames.KMS.ComputationalEncoding

open ExecutableCandidateEnumeration ExecutableSourceEncoding.Raw ExecutableRowReduction
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- Compare the two block ranks and the joint local rank. The desired rank difference is zero
for a 1-to-1 edge and one for a 2-to-2 edge. -/
def frontierEdgeRank (k difference : ℕ) (p : SourcePayload)
    (left right : List Bool × List Bool) : Bool :=
  let ls := frontierLocalSupport p left.1
  let rs := frontierLocalSupport p right.1
  let lr := frontierLocalAmbientRows k p.1 ls left.2
  let rr := frontierLocalAmbientRows k p.1 rs right.2
  let a := frontierPivotRank (lr ++ frontierEquationRows p right.1)
  let b := frontierPivotRank (rr ++ frontierEquationRows p left.1)
  let ab := frontierPivotRank (lr ++ rr)
  decide (ls.length = 3 * k) && decide (rs.length = 3 * k) &&
    decide (a = b) && decide (a + difference = ab)

theorem frontierEdgeRank_computableInPolyTime (k difference : ℕ) :
    ComputableInPolyTime
      (fun x : (SourcePayload × (List Bool × List Bool)) × (List Bool × List Bool) =>
        frontierEdgeRank k difference x.1.1 x.1.2 x.2)
      (encPair (encPair (encPair encUnary (encPair encUnary encBits)) (encPair encBits encBits))
        (encPair encBits encBits)) encBool := by
  let source := encPair encUnary (encPair encUnary encBits)
  let code := encPair encBits encBits
  have hx := fst (encPair source code) code
  have hp := hx.fst'
  have hl := hx.snd'
  have hr := snd (encPair source code) code
  have hlInput := hp.prod hl.fst'
  have hrInput := hp.prod hr.fst'
  have hls := frontierLocalSupport_computableInPolyTime.comp hlInput
  have hrs := frontierLocalSupport_computableInPolyTime.comp hrInput
  have hlRows := (frontierLocalAmbientRows_computableInPolyTime k).comp (hp.fst'.prod (hls.prod hl.snd'))
  have hrRows := (frontierLocalAmbientRows_computableInPolyTime k).comp (hp.fst'.prod (hrs.prod hr.snd'))
  have hle := frontierEquationRows_computableInPolyTime.comp hlInput
  have hre := frontierEquationRows_computableInPolyTime.comp hrInput
  have rank := frontierPivotRank_computableInPolyTime
  have ha := rank.comp (listAppend' hlRows hre)
  have hb := rank.comp (listAppend' hrRows hle)
  have hab := rank.comp (listAppend' hlRows hrRows)
  exact bool_and' (bool_and' (bool_and'
    (unary_eq' ((length_list encUnary).comp hls) (const (3 * k)))
    (unary_eq' ((length_list encUnary).comp hrs) (const (3 * k))))
    (unary_eq' ha hb)) (unary_eq' (unary_add' ha (const difference)) hab)

theorem frontierEdgeRank_eq_raw (k n m : ℕ) (bits : List Bool)
    (left right : RawCandidateCode m k) :
    let T := sourceTableDecode (rawSourceBitsOfList n m bits)
    let l := (List.ofFn left.1, List.ofFn left.2)
    let r := (List.ofFn right.1, List.ofFn right.2)
    (frontierEdgeRank k 0 (n, m, bits) l r =
      rawOneToOneRankTestDirect? T left.1 left.2 right.1 right.2) ∧
    (frontierEdgeRank k 1 (n, m, bits) l r =
      rawTwoToTwoRankTestDirect? T left.1 left.2 right.1 right.2) := by
  dsimp only
  constructor <;>
    dsimp only [frontierEdgeRank, Prod.fst, Prod.snd] <;>
    simp only [frontierLocalAmbientRows_eq_raw, frontierEquationRows_eq_raw, ← List.map_append,
      frontierPivotRank_eq] <;>
    simp only [frontierLocalSupport_eq_raw, List.length_map,
      rawOneToOneRankTestDirect?, rawTwoToTwoRankTestDirect?, oneToOneRankTestFromRows,
      twoToTwoRankTestFromRows, rawBlockSpanGeneratorRowsDirect, rawLocalSpanPairGeneratorRowsDirect] <;>
    by_cases hl : (rawLocalSupportList (sourceTableDecode (rawSourceBitsOfList n m bits)) left.1).length = 3 * k <;>
    by_cases hr : (rawLocalSupportList (sourceTableDecode (rawSourceBitsOfList n m bits)) right.1).length = 3 * k <;>
    apply Bool.eq_iff_iff.mpr <;> simp [hl, hr] <;>
    exact ⟨fun h => decide_eq_true h, fun h => of_decide_eq_true h⟩

/-- Compute the ordered block basis, with equation rows selected by a separate header. -/
def frontierBlockBasis (k : ℕ) (p : SourcePayload) (code : List Bool × List Bool)
    (equations : List Bool) : List (ℕ × List Bool) :=
  frontierPivotBasis (frontierLocalAmbientRows k p.1 (frontierLocalSupport p code.1) code.2 ++
    frontierEquationRows p equations)

theorem frontierBlockBasis_computableInPolyTime (k : ℕ) :
    ComputableInPolyTime
      (fun x : (SourcePayload × (List Bool × List Bool)) × List Bool =>
        frontierBlockBasis k x.1.1 x.1.2 x.2)
      (encPair (encPair (encPair encUnary (encPair encUnary encBits)) (encPair encBits encBits))
        encBits) (encList (encPair encUnary encBits)) := by
  let source := encPair encUnary (encPair encUnary encBits)
  let code := encPair encBits encBits
  have hx := fst (encPair source code) encBits
  have hp := hx.fst'
  have hs := frontierLocalSupport_computableInPolyTime.comp (hp.prod hx.snd'.fst')
  have hr := (frontierLocalAmbientRows_computableInPolyTime k).comp
    (hp.fst'.prod (hs.prod hx.snd'.snd'))
  have he := frontierEquationRows_computableInPolyTime.comp
    (hp.prod (snd (encPair source code) encBits))
  exact frontierPivotBasis_computableInPolyTime.comp (listAppend' hr he)

open ExecutableColorEncoding in
theorem frontierBlockBasis_eq_raw (k n m : ℕ) (bits : List Bool)
    (code : RawCandidateCode m k) (equations : Fin m → Bool) :
    frontierBlockBasis k (n, m, bits) (List.ofFn code.1, List.ofFn code.2) (List.ofFn equations) =
      (rawBlockSpanBasisRowsDirect (sourceTableDecode (rawSourceBitsOfList n m bits))
        code.1 code.2 equations).map (fun b => (b.1.val, List.ofFn b.2)) := by
  dsimp only [frontierBlockBasis, Prod.fst, Prod.snd]
  rw [frontierLocalAmbientRows_eq_raw, frontierEquationRows_eq_raw, ← List.map_append,
    frontierPivotBasis_eq]
  rfl

theorem reduceRows_length_le {n : ℕ} (rows : List (BoolVector n)) :
    (reduceRows rows).length ≤ rows.length := by
  have hfold (rows : List (BoolVector n)) (basis : List (PivotRow n)) :
      (rows.foldl insertPivotRow basis).length ≤ basis.length + rows.length := by
    induction rows generalizing basis with
    | nil => simp
    | cons row rest ih =>
      simp only [List.foldl_cons, List.length_cons]
      have hstep := insertPivotRow_length_le basis row
      have htail := ih (insertPivotRow basis row)
      omega
  simpa [reduceRows] using hfold rows []

open ExecutableColorEncoding in
/-- A block basis has at most one pivot per local generator and per selected equation. -/
theorem rawBlockBasis_length_le_cap {n m k : ℕ} (T : SourceTable n m)
    (code : RawCandidateCode m k) (equations : Fin m → Bool)
    (hheader : rawHeaderCardValid? k equations = true) :
    (rawBlockSpanBasisRowsDirect T code.1 code.2 equations).length ≤ 2 ^ (3 * k) + k := by
  have hlocal : (rawLocalAmbientGeneratorRowsDirect T code.1 code.2).length ≤ 2 ^ (3 * k) := by
    unfold rawLocalAmbientGeneratorRowsDirect
    rw [List.length_map]
    have hlen := congrArg List.length (sourceFinList_map_val (2 ^ (3 * k)))
    simp only [List.length_map, List.length_reverse, List.length_range] at hlen
    exact (List.length_filter_le _ _).trans hlen.le
  have heq : (rawEquationGeneratorRows T equations).length = k := by
    simpa [rawHeaderCardValid?, rawEquationGeneratorRows, rawSelectedEquationList] using hheader
  unfold rawBlockSpanBasisRowsDirect rawBlockSpanGeneratorRowsDirect
  exact (reduceRows_length_le _).trans (by simp [heq, hlocal])

end UniqueGames.KMS.ComputationalEncoding
