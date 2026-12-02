import PCP.HarshaSudan.Encoded.CNF.FrontierTree
import PCP.HarshaSudan.Encoded.CNF.FrontierCube
import PCP.BenSassonSudan.Theorem9.CanonicalExtension
import PCP.BenSassonSudan.Routing.Address

/-! Source addresses of literal occurrences and bounded inverse lookup. -/

namespace PCP.HarshaSudan

/-- Count occurrences of a variable before a specified clause and literal offset. -/
def frontierOccurrenceRank (w : List Bool) (j c t : ℕ) : ℕ :=
  let clauses := frontierLayoutClauses w
  let preceding := (clauses.take c).flatten ++ (clauses.getD c []).take t
  preceding.countP fun l => decide (l.2 = j)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierOccurrenceRank_computableInPolyTime :
    ComputableInPolyTime (fun p : List Bool × ℕ × ℕ × ℕ =>
      frontierOccurrenceRank p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encUnary
        (Turing.MultiTapeTM.encPair encUnary encUnary))) encUnary := by
  let lit := Turing.MultiTapeTM.encPair encBool encUnary
  let offsets := Turing.MultiTapeTM.encPair encUnary encUnary
  let indices := Turing.MultiTapeTM.encPair encUnary offsets
  let input := Turing.MultiTapeTM.encPair encBits indices
  have hclauses := frontierLayoutClauses_computableInPolyTime.comp (fst encBits indices)
  have hi := snd encBits indices
  have hc := hi.snd'.fst'
  have ht := hi.snd'.snd'
  have hpre := (flatten lit).comp (listTakeWithInput hclauses hc)
  have hcurrent := listTakeWithInput (listGetDWithInput hclauses hc []) ht
  have htest := unary_eq' (snd input lit |>.snd') ((hi.comp (fst input lit)).fst')
  exact countPWithInput (test := fun p (l : Bool × ℕ) => decide (l.2 = p.2.1))
    (listAppend' hpre hcurrent) htest

/-- Address of the variable occurrence feeding this literal leaf, or zero for an empty leaf. -/
def frontierPrescribedSource (w : List Bool) (n : ℕ) : ℕ :=
  (frontierLeafLiteral w n).elim 0 fun l =>
    let i := frontierBlockSearch w n
    frontierAllocationPosition w l.2 + frontierOccurrenceRank w l.2
      (i - frontierLayoutNumVars w) (n - frontierAllocationPosition w i)

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierPrescribedSource_computableInPolyTime :
    ComputableInPolyTime (fun p : List Bool × ℕ => frontierPrescribedSource p.1 p.2)
      (Turing.MultiTapeTM.encPair encBits encUnary) encUnary := by
  let lit := Turing.MultiTapeTM.encPair encBool encUnary
  let input := Turing.MultiTapeTM.encPair encBits encUnary
  have hp := fst input lit
  have hw := hp.fst'
  have hn := hp.snd'
  have hj := (snd input lit).snd'
  have hi := frontierBlockSearch_computableInPolyTime.comp hp
  have hv := frontierLayoutNumVars_computableInPolyTime.comp hw
  have hc := unary_sub' hi hv
  have ht := unary_sub' hn (frontierAllocationPosition_computableInPolyTime.comp (hw.prod hi))
  have hrank := frontierOccurrenceRank_computableInPolyTime.comp (hw.prod (hj.prod (hc.prod ht)))
  have hbase := frontierAllocationPosition_computableInPolyTime.comp (hw.prod hj)
  exact optionElimWithInput (body := fun (p : List Bool × ℕ) (l : Bool × ℕ) =>
    frontierAllocationPosition p.1 l.2 + frontierOccurrenceRank p.1 l.2
      (frontierBlockSearch p.1 p.2 - frontierLayoutNumVars p.1)
      (p.2 - frontierAllocationPosition p.1 (frontierBlockSearch p.1 p.2)))
    frontierLeafLiteral_computableInPolyTime (const 0) (unary_add' hbase hrank)

/-- Find the first preimage in the bounded source cube, defaulting to the cube size. -/
def frontierRoutingInverse (count : ℕ) (route : ℕ → ℕ) (target : ℕ) : ℕ :=
  ((List.range count).find? (fun i => decide (route i = target))).getD count

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierRoutingInverse_computableInPolyTime {X : Type} {enc : X ↪ List Bool}
    {count target : X → ℕ} {route : X → ℕ → ℕ}
    (hn : ComputableInPolyTime count enc encUnary)
    (ht : ComputableInPolyTime target enc encUnary)
    (hr : ComputableInPolyTime (fun p : X × ℕ => route p.1 p.2) (encPair enc encUnary) encUnary) :
    ComputableInPolyTime (fun x => frontierRoutingInverse (count x) (route x) (target x)) enc encUnary :=
  optionGetDWithInput
    (findWithInput (range.comp hn) (unary_eq' hr (ht.comp (fst enc encUnary)))) hn

open PCP.BenSassonSudan in
/-- The source routing permutation obtained by filling the unused addresses in order. -/
def frontierSourcePermutation (C scale : ℕ) (w : List Bool) (n : ℕ) : ℕ :=
  CnfAlloc.canonicalInjExtension (2 ^ frontierSourceCubeDimension C scale w)
    (frontierPrescribedSource w) (fun i => (frontierLeafLiteral w i).isSome) n

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierSourcePermutation_computableInPolyTime (C scale : ℕ) :
    ComputableInPolyTime (fun p : List Bool × ℕ => frontierSourcePermutation C scale p.1 p.2)
      (Turing.MultiTapeTM.encPair encBits encUnary) encUnary := by
  let input := Turing.MultiTapeTM.encPair encBits encUnary
  have hw := (fst encBits encUnary).comp (fst input encUnary)
  have hi := snd input encUnary
  have harg := hw.prod hi
  exact canonicalInjExtension_computableInPolyTime
    ((frontierSourceCubeCount_computableInPolyTime C scale).comp (fst encBits encUnary))
    (snd encBits encUnary) (optionIsSome (frontierLeafLiteral_computableInPolyTime.comp harg))
    (frontierPrescribedSource_computableInPolyTime.comp harg)

/-- Recover the numbered inverse of the concrete source routing permutation. -/
def frontierSourceInverse (C scale : ℕ) (w : List Bool) (i : ℕ) : ℕ :=
  frontierRoutingInverse (2 ^ frontierSourceCubeDimension C scale w)
    (frontierSourcePermutation C scale w) i

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierSourceInverse_computableInPolyTime (C scale : ℕ) :
    ComputableInPolyTime (fun p : List Bool × ℕ => frontierSourceInverse C scale p.1 p.2)
      (Turing.MultiTapeTM.encPair encBits encUnary) encUnary := by
  let input := Turing.MultiTapeTM.encPair encBits encUnary
  have hw := (fst encBits encUnary).comp (fst input encUnary)
  exact frontierRoutingInverse_computableInPolyTime
    ((frontierSourceCubeCount_computableInPolyTime C scale).comp (fst encBits encUnary))
    (snd encBits encUnary) ((frontierSourcePermutation_computableInPolyTime C scale).comp
      (hw.prod (snd input encUnary)))

open PCP.BenSassonSudan in
theorem frontierOccurrenceRank_eq_layout (w : List Bool) (j c t : ℕ) :
    frontierOccurrenceRank w j c t = CnfAlloc.rankOf (frontierLayoutCNF w) j c t := by
  let clauses := frontierLayoutClauses w
  have hcount (l : List (Bool × ℕ)) :
      (l.map Prod.swap).countP (CnfAlloc.isVar j) = l.countP (fun a => decide (a.2 = j)) := by
    rw [List.countP_map]
    rfl
  have hpre (cs : List (List (Bool × ℕ))) :
      cs.flatten.countP (fun a => decide (a.2 = j)) =
        (cs.map fun cl => (cl.map Prod.swap).countP (CnfAlloc.isVar j)).sum := by
    induction cs with
    | nil => rfl
    | cons cl cs ih => simp [List.countP_append, hcount, ih]
  have hat : clauseAt (frontierLayoutCNF w) c = (clauses.getD c []).map Prod.swap := by
    simp only [clauseAt, frontierLayoutCNF, clauses, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases (frontierLayoutClauses w)[c]? <;> rfl
  unfold frontierOccurrenceRank CnfAlloc.rankOf CnfAlloc.occPre
  dsimp only
  rw [List.countP_append, hpre, hat, List.countPBefore_eq_countP_take, ← List.map_take, hcount]
  simp [frontierLayoutCNF, List.map_map, Function.comp_def, clauses]

open PCP.BenSassonSudan in
theorem frontierLayoutNumVars_eq_layout (w : List Bool) :
    frontierLayoutNumVars w = CnfAlloc.numVars (frontierLayoutCNF w) := by
  have hmax (l : List ℕ) (a : ℕ) : l.foldl max a = max a (l.toFinset.sup id) := by
    induction l generalizing a with
    | nil => simp
    | cons x xs ih => simp [ih, Finset.sup_insert, max_assoc]
  unfold frontierLayoutNumVars CnfAlloc.numVars
  rw [hmax, zero_max]
  congr 2
  unfold LayoutLiteral.maxVar
  change _ = ((frontierLayoutCNF w).vars.toFinset.sup id)
  congr 1
  unfold frontierLayoutCNF Cslib.Logic.PL.CNF.vars
  simp [List.map_flatten, List.map_map, Function.comp_def]

open PCP.BenSassonSudan in
theorem frontierSourceOccurrenceCount_eq_layout (w : List Bool) (i : ℕ) :
    frontierSourceOccurrenceCount w i = CnfAlloc.occCount (frontierLayoutCNF w) i := by
  have h := frontierOccurrenceRank_eq_layout w i (frontierLayoutClauses w).length 0
  simpa [frontierOccurrenceRank, frontierSourceOccurrenceCount, List.countP_eq_length_filter,
    CnfAlloc.rankOf, CnfAlloc.occCount, frontierLayoutCNF] using h

open PCP.BenSassonSudan in
theorem frontierBlockDemand_clog_eq_layout (w : List Bool) (i : ℕ) :
    Nat.clog 2 (frontierBlockDemand w i) = CnfAlloc.bexpFun (frontierLayoutCNF w) i := by
  have hclause (c : ℕ) : ((frontierLayoutClauses w).getD c []).length =
      (clauseAt (frontierLayoutCNF w) c).length := by
    simp only [clauseAt, frontierLayoutCNF, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases (frontierLayoutClauses w)[c]? <;> simp
  simp only [frontierBlockDemand, frontierLayoutNumVars_eq_layout, CnfAlloc.bexpFun,
    frontierSourceOccurrenceCount_eq_layout, hclause]
  split <;> rfl

open PCP.BenSassonSudan in
theorem frontierAllocationPosition_eq_layout (w : List Bool) (i : ℕ) :
    frontierAllocationPosition w i = apos (CnfAlloc.bexpFun (frontierLayoutCNF w)) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [frontierAllocationPosition, List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    change frontierAllocationStep w (frontierAllocationPosition w i) i = _
    rw [ih, apos_succ]
    simp only [frontierAllocationStep, frontierBlockDemand_clog_eq_layout]
    rfl

open PCP.BenSassonSudan in
theorem frontierTreeUsage_eq_layout (source : List Bool) (k i q : ℕ)
    (hk : layoutBudget (frontierLayoutCNF source) ≤ 2 ^ k) :
    frontierTreeUsage source (2 ^ i) q =
      (CnfAlloc.layout (frontierLayoutCNF source) k hk).usedNode i q := by
  have hl : (frontierLayoutClauses source).length = (frontierLayoutCNF source).length := by
    simp [frontierLayoutCNF]
  simp only [frontierTreeUsage, hl, frontierAllocationPosition_eq_layout,
    frontierLayoutNumVars_eq_layout, CnfLayout.usedNode, CnfAlloc.layout, CnfAlloc.cbase]
  rfl

open PCP.BenSassonSudan in
theorem frontierBlockSearch_eq_layout (w : List Bool) (n : ℕ) :
    frontierBlockSearch w n = CnfAlloc.leafIdx (frontierLayoutCNF w) n := by
  have hlen : (frontierLayoutClauses w).length = (frontierLayoutCNF w).length := by
    simp [frontierLayoutCNF]
  simp [frontierBlockSearch, frontierLayoutNumVars_eq_layout, hlen, CnfAlloc.leafIdx, bidx,
    CnfAlloc.numBlocks, frontierAllocationPosition_eq_layout, frontierBlockDemand_clog_eq_layout]

open PCP.BenSassonSudan in
theorem frontierLeafLiteral_eq_layout (w : List Bool) (n : ℕ) :
    frontierLeafLiteral w n =
      (CnfAlloc.leafLit (frontierLayoutCNF w) n).map
        Prod.swap := by
  have hclauses : frontierLayoutClauses w = (frontierLayoutCNF w).map (List.map Prod.swap) := by
    simp [frontierLayoutCNF, List.map_map, Function.comp_def]
  simp only [frontierLeafLiteral, frontierBlockSearch_eq_layout, frontierLayoutNumVars_eq_layout,
    frontierAllocationPosition_eq_layout, hclauses]
  let φ := frontierLayoutCNF w
  let i := CnfAlloc.leafIdx φ n
  let o := CnfAlloc.leafOff φ n
  change (if CnfAlloc.numVars φ ≤ i ∧
      o < ((φ.map (List.map Prod.swap)).getD (i - CnfAlloc.numVars φ) []).length
    then some (((φ.map (List.map Prod.swap)).getD
      (i - CnfAlloc.numVars φ) []).getD o (false, 0)) else none) = _
  have hr : CnfAlloc.leafLit φ n =
      if CnfAlloc.numVars φ ≤ i ∧ i < CnfAlloc.numBlocks φ then
        (clauseAt φ (i - CnfAlloc.numVars φ))[o]? else none := rfl
  rw [hr]
  by_cases hv : CnfAlloc.numVars φ ≤ i
  · by_cases hi : i < CnfAlloc.numBlocks φ
    · have hc : i - CnfAlloc.numVars φ < φ.length := by
        unfold CnfAlloc.numBlocks at hi
        omega
      simp only [hv, hi, ite_true, true_and]
      rw [CnfLayout.clauseAt_eq hc,
        List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_map]
      by_cases ho : o < (φ[i - CnfAlloc.numVars φ]'hc).length
      · rw [ite_eq_left (by simpa using ho), List.getD_eq_getElem _ _ (by simpa using ho),
          List.getElem_map, List.getElem?_eq_getElem ho]
        rfl
      · rw [ite_eq_right (by simpa using ho), List.getElem?_eq_none (by omega)]
        rfl
    · have hc : φ.length ≤ i - CnfAlloc.numVars φ := by
        unfold CnfAlloc.numBlocks at hi
        omega
      simp [hi, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none hc]
  · simp [hv]

open PCP.BenSassonSudan in
theorem frontierPrescribedSource_eq_layout (w : List Bool) (n : ℕ) :
    frontierPrescribedSource w n = CnfAlloc.psrc (frontierLayoutCNF w) n := by
  simp only [frontierPrescribedSource, frontierLeafLiteral_eq_layout, CnfAlloc.psrc]
  cases CnfAlloc.leafLit (frontierLayoutCNF w) n with
  | none => rfl
  | some l =>
    simp only [Option.map_some, Option.elim_some, frontierAllocationPosition_eq_layout,
      frontierOccurrenceRank_eq_layout, frontierBlockSearch_eq_layout, frontierLayoutNumVars_eq_layout,
      CnfAlloc.vbase, CnfAlloc.leafClause, CnfAlloc.leafOff]
    rfl

open PCP.BenSassonSudan in
theorem frontierSourcePermutation_eq_layout (C scale : ℕ) (w : List Bool) :
    frontierSourcePermutation C scale w =
      CnfAlloc.src (frontierLayoutCNF w) (frontierSourceCubeDimension C scale w) := by
  have hleaf : (fun i => (frontierLeafLiteral w i).isSome) =
      fun i => (CnfAlloc.leafLit (frontierLayoutCNF w) i).isSome := by
    funext i
    rw [frontierLeafLiteral_eq_layout]
    cases CnfAlloc.leafLit (frontierLayoutCNF w) i <;> rfl
  unfold frontierSourcePermutation CnfAlloc.src
  rw [funext (frontierPrescribedSource_eq_layout w), hleaf]

open PCP.BenSassonSudan in
theorem frontierSourceInverse_eq_layout (C scale : ℕ) (w : List Bool) (i : ℕ) :
    frontierSourceInverse C scale w i =
      CnfAlloc.srcInv (frontierLayoutCNF w) (frontierSourceCubeDimension C scale w) i := by
  rw [frontierSourceInverse, frontierSourcePermutation_eq_layout]
  rfl

open PCP.BenSassonSudan in
theorem frontierSourceBlockExponent_eq_layout (source : List Bool) (leaf : ℕ) :
    frontierSourceBlockExponent source leaf = CnfAlloc.bexp (frontierLayoutCNF source) leaf := by
  have hlen : (frontierLayoutClauses source).length = (frontierLayoutCNF source).length := by
    simp [frontierLayoutCNF]
  simp [frontierSourceBlockExponent, frontierBlockSearch_eq_layout, frontierLayoutNumVars_eq_layout,
    frontierBlockDemand_clog_eq_layout, hlen, CnfAlloc.bexp, CnfAlloc.leafIdx, bexpOf,
    CnfAlloc.numBlocks]
  rfl

open PCP.BenSassonSudan in
theorem frontierSourceInverse_of_sourcePermutation {ι : Type} [LayoutLiteral ι]
    {C scale k : ℕ} (w : List Bool) (φ : List (List ι))
    (hk : frontierSourceCubeDimension C scale w = k)
    (hbudget : layoutBudget φ ≤ 2 ^ k)
    (hsrc : frontierSourcePermutation C scale w = CnfAlloc.src φ k)
    (i : Fin (2 ^ k)) :
    frontierSourceInverse C scale w i =
      ((routingAddressEquiv k).permCongr (CnfAlloc.routingPerm φ k hbudget).symm i).val := by
  unfold frontierSourceInverse
  rw [hk, hsrc]
  change CnfAlloc.srcInv φ k i.val =
    wnum (wordOfNat k (CnfAlloc.srcInv φ k (wnum (wordOfNat k i.val))))
  rw [wnum_wordOfNat i.isLt, wnum_wordOfNat (CnfAlloc.srcInv_spec φ k hbudget _ i.isLt).1]

end PCP.HarshaSudan
