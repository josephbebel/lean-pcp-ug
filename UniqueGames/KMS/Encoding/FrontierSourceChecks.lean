import UniqueGames.KMS.Encoding.FrontierSourceParser
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

namespace UniqueGames.KMS.ComputationalEncoding

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

abbrev SourcePayload := ℕ × ℕ × List Bool

/-- Incidence bit at row `e`, column `i`, with the right-hand side in the last column. -/
def frontierSourceBit (p : SourcePayload) (e i : ℕ) : Bool :=
  p.2.2.getD (e * (p.1 + 1) + i) false

theorem frontierSourceBit_computableInPolyTime :
    ComputableInPolyTime (fun p : (SourcePayload × ℕ) × ℕ =>
      frontierSourceBit p.1.1 p.1.2 p.2)
      (encPair (encPair (encPair encUnary (encPair encUnary encBits)) encUnary) encUnary)
      encBool := by
  let source := encPair encUnary (encPair encUnary encBits)
  let row := encPair source encUnary
  have hrow := fst row encUnary
  have hs := hrow.fst'
  exact bitsGetDWithInput hs.snd'.snd'
    (unary_add' (unary_mul' hrow.snd' (unary_add' hs.fst' (const 1))) (snd row encUnary)) false

def frontierSourceCardValid (p : SourcePayload) : Bool :=
  (List.range p.2.1).all fun e => decide ((List.range p.1).countP (frontierSourceBit p e) = 3)

def frontierSourceDegreeFive (p : SourcePayload) : Bool :=
  (List.range p.1).all fun i =>
    decide ((List.range p.2.1).countP (fun e => frontierSourceBit p e i) = 5)

theorem frontierSourceCardValid_computableInPolyTime :
    ComputableInPolyTime frontierSourceCardValid
      (encPair encUnary (encPair encUnary encBits)) encBool := by
  let source := encPair encUnary (encPair encUnary encBits)
  have hcount := countPWithInput
    ((range.comp (fst encUnary (encPair encUnary encBits))).comp (fst source encUnary))
    (test := fun x i => frontierSourceBit x.1 x.2 i)
    frontierSourceBit_computableInPolyTime
  apply (allWithInput (range.comp ((fst encUnary encBits).comp (snd encUnary (encPair encUnary encBits))))
    (test := fun p e => decide ((List.range p.1).countP (frontierSourceBit p e) = 3))
    (unary_eq' hcount (const 3))).of_enc_eq
  intro p
  simp [frontierSourceCardValid, Function.comp_def]

theorem frontierSourceDegreeFive_computableInPolyTime :
    ComputableInPolyTime frontierSourceDegreeFive
      (encPair encUnary (encPair encUnary encBits)) encBool := by
  let source := encPair encUnary (encPair encUnary encBits)
  let column := encPair source encUnary
  have hp := fst column encUnary
  have he := snd column encUnary
  have hbit := frontierSourceBit_computableInPolyTime.comp ((hp.fst'.prod he).prod hp.snd')
  have hcount := countPWithInput
    ((range.comp (fst encUnary encBits |>.comp (snd encUnary (encPair encUnary encBits)))).comp (fst source encUnary))
    (test := fun x e => frontierSourceBit x.1 e x.2) (by simpa only [Function.comp_def] using hbit)
  apply (allWithInput (range.comp (fst encUnary (encPair encUnary encBits)))
    (test := fun p i => decide ((List.range p.2.1).countP (fun e => frontierSourceBit p e i) = 5))
    (unary_eq' hcount (const 5))).of_enc_eq
  intro p
  rfl

/-- Check that distinct equations share at most one variable. -/
def frontierSourceSharedCount (p : SourcePayload) (e f : ℕ) : ℕ :=
  (List.range p.1).countP (fun i => frontierSourceBit p e i && frontierSourceBit p f i)

def frontierSourcePairwiseThin (p : SourcePayload) : Bool :=
  (List.range p.2.1).all fun e =>
    (List.range p.2.1).all fun f =>
      decide (e = f) || decide (frontierSourceSharedCount p e f ≤ 1)

theorem frontierSourceSharedCount_computableInPolyTime :
    ComputableInPolyTime (fun x : (SourcePayload × ℕ) × ℕ =>
      frontierSourceSharedCount x.1.1 x.1.2 x.2)
      (encPair (encPair (encPair encUnary (encPair encUnary encBits)) encUnary) encUnary) encUnary := by
  let source := encPair encUnary (encPair encUnary encBits)
  let row := encPair source encUnary
  let pairRows := encPair row encUnary
  have hn := fst encUnary (encPair encUnary encBits)
  have hp := (fst row encUnary).fst'
  have he := (fst row encUnary).snd'
  have hf := snd row encUnary
  have h := fst pairRows encUnary
  have hi := snd pairRows encUnary
  have hb₁ := frontierSourceBit_computableInPolyTime.comp (((hp.comp h).prod (he.comp h)).prod hi)
  have hb₂ := frontierSourceBit_computableInPolyTime.comp (((hp.comp h).prod (hf.comp h)).prod hi)
  exact countPWithInput ((range.comp hn).comp hp)
    (test := fun x i => frontierSourceBit x.1.1 x.1.2 i && frontierSourceBit x.1.1 x.2 i)
    (by simpa only [Function.comp_def] using bool_and' hb₁ hb₂)

theorem frontierSourcePairwiseThin_computableInPolyTime :
    ComputableInPolyTime frontierSourcePairwiseThin
      (encPair encUnary (encPair encUnary encBits)) encBool := by
  let source := encPair encUnary (encPair encUnary encBits)
  let row := encPair source encUnary
  have hrows := range.comp ((fst encUnary encBits).comp (snd encUnary (encPair encUnary encBits)))
  have he := (fst row encUnary).snd'
  have hf := snd row encUnary
  have hcount := frontierSourceSharedCount_computableInPolyTime
  have hrow := allWithInput (hrows.comp (fst source encUnary))
    (test := fun x f => decide (x.2 = f) || decide (frontierSourceSharedCount x.1 x.2 f ≤ 1))
    (bool_or' (unary_eq' he hf) (unary_le' hcount (const 1)))
  exact allWithInput hrows
    (test := fun p e => (List.range p.2.1).all fun f =>
      decide (e = f) || decide (frontierSourceSharedCount p e f ≤ 1))
    (by simpa only [Function.comp_def] using hrow)

open ExecutableSourceEncoding.Raw in
theorem sourceFinList_map_val : ∀ n : ℕ, (finList n).map Fin.val = (List.range n).reverse
  | 0 => by simp [finList]
  | n + 1 => by
    simp only [finList, List.map_cons, List.map_map, Function.comp_def, List.range_succ,
      List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
    rw [← sourceFinList_map_val n]

open ExecutableSourceEncoding.Raw in
theorem sourceRange_countP (n : ℕ) (test : ℕ → Bool) :
    (List.range n).countP test = ((finList n).filter (fun i => test i.val)).length := by
  rw [← List.countP_eq_length_filter, ← List.countP_reverse, ← sourceFinList_map_val]
  simp only [List.countP_map, Function.comp_def]

open ExecutableSourceEncoding.Raw in
theorem sourceRange_all (n : ℕ) (test : ℕ → Bool) :
    (List.range n).all test = (finList n).all (fun i => test i.val) := by
  rw [← List.all_reverse, ← sourceFinList_map_val, List.all_map]
  rfl

open ExecutableSourceEncoding.Raw in
theorem frontierSourceCardValid_eq (n m : ℕ) (bits : List Bool) :
    frontierSourceCardValid (n, m, bits) = sourceCardValid? (rawSourceBitsOfList n m bits) := by
  rw [frontierSourceCardValid, sourceCardValid?, sourceRange_all]
  apply congrArg ((finList m).all)
  funext e
  rw [sourceRange_countP]
  apply Bool.eq_iff_iff.mpr
  change _ ↔ Nat.beq ((finList n).filter (fun i => frontierSourceBit (n, m, bits) e.val i.val)).length 3 = true
  simp

open ExecutableSourceEncoding.Raw in
theorem frontierSourceDegreeFive_eq (n m : ℕ) (bits : List Bool) :
    frontierSourceDegreeFive (n, m, bits) = sourceDegreeFive? (rawSourceBitsOfList n m bits) := by
  rw [frontierSourceDegreeFive, sourceDegreeFive?, sourceRange_all]
  apply congrArg ((finList n).all)
  funext i
  rw [sourceRange_countP]
  apply Bool.eq_iff_iff.mpr
  simp [sourceVariableDegree, sourceVarBit, sourceBitIndex, rawSourceBitsOfList, frontierSourceBit]

open ExecutableSourceEncoding.Raw in
theorem frontierSourcePairwiseThin_eq (n m : ℕ) (bits : List Bool) :
    frontierSourcePairwiseThin (n, m, bits) = sourcePairwiseThin? (rawSourceBitsOfList n m bits) := by
  rw [frontierSourcePairwiseThin, sourcePairwiseThin?, sourceRange_all]
  apply congrArg ((finList m).all)
  funext e
  rw [sourceRange_all]
  apply congrArg ((finList m).all)
  funext f
  rw [frontierSourceSharedCount, sourceRange_countP]
  apply Bool.eq_iff_iff.mpr
  by_cases h : e.val = f.val <;>
    simp [h, sourceRowsShareCount, sourceVarBit, sourceBitIndex, rawSourceBitsOfList, frontierSourceBit]

/-- Parse the source and validate its dimensions and regularity. The payload is retained for
the output writer, which uses the flag to select the fallback on invalid input. -/
def frontierCheckedSource (bits : List Bool) : Bool × SourcePayload :=
  let parsed := frontierSourceParse bits
  let p := parsed.2
  (parsed.1 && decide (p.2.2.length = p.2.1 * (p.1 + 1)) &&
    frontierSourceCardValid p && frontierSourcePairwiseThin p && frontierSourceDegreeFive p, p)

theorem frontierCheckedSource_computableInPolyTime :
    ComputableInPolyTime frontierCheckedSource encBits
      (encPair encBool (encPair encUnary (encPair encUnary encBits))) := by
  have h := frontierSourceParse_computableInPolyTime
  have hp := h.snd'
  have hsize := unary_eq' (length_bits.comp hp.snd'.snd')
    (unary_mul' hp.snd'.fst' (unary_add' hp.fst' (const 1)))
  have hvalid := bool_and' (bool_and' (bool_and' (bool_and' h.fst' hsize)
    (frontierSourceCardValid_computableInPolyTime.comp hp))
    (frontierSourcePairwiseThin_computableInPolyTime.comp hp))
    (frontierSourceDegreeFive_computableInPolyTime.comp hp)
  exact hvalid.prod hp

open ExecutableSourceEncoding in
theorem frontierSourceChecks_eq (n m : ℕ) (bits : List Bool) :
    let b := rawSourceBitsOfList n m bits
    frontierSourceCardValid (n, m, bits) = sourceCardValid? b ∧
    frontierSourcePairwiseThin (n, m, bits) = sourcePairwiseThin? b ∧
    frontierSourceDegreeFive (n, m, bits) = sourceDegreeFive? b := by
  have hvars (b : SourceBitString n m) (e : Fin m) :
      Raw.sourceTableVarsFinset (Raw.sourceTableDecode b) e = sourceEquationVars b e := by
    ext i
    simp only [Raw.sourceTableVarsFinset, sourceEquationVars, Finset.mem_filter, Finset.mem_univ, true_and]
    change b (Raw.sourceBitIndex e ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = true ↔
      b (sourceBitIndex e ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = true
    have hi (j : Fin (n + 1)) : Raw.sourceBitIndex e j = sourceBitIndex e j := by
      apply Fin.ext
      simp [Raw.sourceBitIndex, sourceBitIndex, finProdFinEquiv, Nat.add_comm, Nat.mul_comm]
    rw [hi]
  refine ⟨?_, ?_, ?_⟩
  · rw [frontierSourceCardValid_eq]
    apply Bool.eq_iff_iff.mpr
    rw [sourceCardValid?_iff]
    simp [Raw.sourceCardValid?, List.all_eq_true, Raw.finList_mem,
      Raw.sourceRowVarCount_sourceTableDecode, hvars]
  · rw [frontierSourcePairwiseThin_eq]
    apply Bool.eq_iff_iff.mpr
    rw [sourcePairwiseThin?_iff]
    simp only [Raw.sourcePairwiseThin?, List.all_eq_true, Raw.finList_mem, true_implies]
    constructor
    · intro h e f hne
      have hv : e.val ≠ f.val := fun h => hne (Fin.ext h)
      simpa [hv, Raw.sourceRowsShareCount_sourceTableDecode, hvars] using h e f
    · intro h e f
      by_cases he : e = f
      · subst f
        simp
      · have hv : e.val ≠ f.val := fun h => he (Fin.ext h)
        simpa [hv, Raw.sourceRowsShareCount_sourceTableDecode, hvars] using h e f he
  · rw [frontierSourceDegreeFive_eq]
    apply Bool.eq_iff_iff.mpr
    rw [sourceDegreeFive?_iff]
    simp [Raw.sourceDegreeFive?, List.all_eq_true, Raw.finList_mem,
      Raw.sourceVariableDegree_sourceTableDecode, hvars]

theorem frontierCheckedSource_valid_iff (bits : List Bool) :
    (frontierCheckedSource bits).1 = true ↔ (bundledThreeLinInputDecode bits).isSome = true := by
  rw [bundledThreeLinInputDecode, rawSourceThinDecodeInput_eq_frontier]
  rcases h : frontierSourceParse bits with ⟨valid, n, m, payload⟩
  obtain ⟨hc, ht, hd⟩ := frontierSourceChecks_eq n m payload
  cases valid
  · simp [frontierCheckedSource, h]
  · by_cases hlen : payload.length = m * (n + 1)
    · by_cases hcard : ExecutableSourceEncoding.sourceCardValid? (rawSourceBitsOfList n m payload) = true <;>
        by_cases hthin : ExecutableSourceEncoding.sourcePairwiseThin? (rawSourceBitsOfList n m payload) = true <;>
        by_cases hdegree : ExecutableSourceEncoding.sourceDegreeFive? (rawSourceBitsOfList n m payload) = true <;>
        simp [frontierCheckedSource, h, hc, ht, hd, hlen, hcard, hthin, hdegree,
          ExecutableSourceEncoding.decodeBundledThreeLin?]
    · simp [frontierCheckedSource, h, hlen]

end UniqueGames.KMS.ComputationalEncoding
