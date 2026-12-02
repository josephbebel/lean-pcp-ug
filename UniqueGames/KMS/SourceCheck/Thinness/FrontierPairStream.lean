import UniqueGames.KMS.SourceCheck.FrontierMaterialization
import UniqueGames.KMS.SourceCheck.Thinness.FrontierPairConsumer

/-!
# Compile the ordered thinness records using Frontier

The first record is the top diagonal. The lower first coordinates
follow in descending order, and the top row's remaining records close
the stream. The compiler retains this order and has an empty stream
when the source has no equations.
-/

namespace UniqueGames.KMS.ComputationalEncoding

open ExecutableSourceEncoding.Raw
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

noncomputable section

theorem rawSourcePairInterleave_computableInPolyTime :
    ComputableInPolyTime (fun p : List Bool × List Bool => rawSourcePairInterleave p.1 p.2)
      (encPair encBits encBits) encBits := by
  let input := encPair encBits encBits
  let pairCode := encPair encBool encBool
  have hz := (zip encBool encBool).comp
    ((bitsToList.comp (fst encBits encBits)).prod (bitsToList.comp (snd encBits encBits)))
  exact flatMapToBitsWithInput hz
    ((of_finite (fun p : Bool × Bool => [p.1, p.2]) (encIn := pairCode)).comp
      (snd input pairCode))

theorem rawSourceThinEncodeRecord_computableInPolyTime :
    ComputableInPolyTime rawSourceThinEncodeRecord encBits encBits :=
  ForMathlib.DelimitedBitStream.encodeRecord_computableInPolyTime

def frontierThinPairRecord (p : SourcePayload) (e f : ℕ) : List Bool :=
  rawSourceThinEncodeRecord (if e == f then [] else
    rawSourcePairInterleave (frontierSourceRowWord p e ++ rawSourceRowCellBits .endMarker)
      (frontierSourceRowWord p f ++ rawSourceRowCellBits .endMarker))

theorem frontierThinPairRecord_computableInPolyTime :
    ComputableInPolyTime (fun x : (SourcePayload × ℕ) × ℕ => frontierThinPairRecord x.1.1 x.1.2 x.2)
      (encPair (encPair (encPair encUnary (encPair encUnary encBits)) encUnary) encUnary) encBits := by
  let source := encPair encUnary (encPair encUnary encBits)
  let row := encPair source encUnary
  have hp := (fst row encUnary).fst'
  have he := (fst row encUnary).snd'
  have hf := snd row encUnary
  have hrow := bitsAppend frontierSourceRowWord_computableInPolyTime
    (const (rawSourceRowCellBits .endMarker))
  have hpair := rawSourcePairInterleave_computableInPolyTime.comp
    ((hrow.comp (hp.prod he)).prod (hrow.comp (hp.prod hf)))
  apply (rawSourceThinEncodeRecord_computableInPolyTime.comp
    ((unary_eq' he hf).ite (const []) hpair)).of_enc_eq
  intro x
  simp [frontierThinPairRecord, beq_iff_eq]

/-- The actual binary pair stream, built with the current row writer. -/
def frontierThinPairStream (p : SourcePayload) : List Bool :=
  let m := p.2.1
  let top := m - 1
  let lower := (List.range top).reverse
  if m = 0 then [] else
    [true, false] ++
      lower.flatMap (fun e => (List.range m).reverse.flatMap (frontierThinPairRecord p e)) ++
      lower.flatMap (frontierThinPairRecord p top)

theorem frontierThinPairStream_computableInPolyTime :
    ComputableInPolyTime frontierThinPairStream (encPair encUnary (encPair encUnary encBits)) encBits := by
  let source := encPair encUnary (encPair encUnary encBits)
  have hm := (id' (encIn := source)).snd'.fst'
  have htop := unary_sub' hm (const 1)
  have hlow := reverseRange_computableInPolyTime.comp htop
  have hrows := reverseRange_computableInPolyTime.comp hm
  have hp := fst source encUnary
  have hj := snd source encUnary
  have hrec := frontierThinPairRecord_computableInPolyTime
  have hinner := flatMapToBitsWithInput (hrows.comp hp)
    (f := fun x i => frontierThinPairRecord x.1 x.2 i) hrec
  have hbody := flatMapToBitsWithInput hlow
    (f := fun (p : SourcePayload) e => (List.range p.2.1).reverse.flatMap (frontierThinPairRecord p e))
    (by simpa only [Function.comp_def] using hinner)
  have htail := flatMapToBitsWithInput hlow
    (f := fun p j => frontierThinPairRecord p (p.2.1 - 1) j)
    (hrec.comp ((hp.prod (htop.comp hp)).prod hj))
  apply ((unary_eq' hm (const 0)).ite (const [])
    (bitsAppend (bitsAppend (const [true, false]) hbody) htail)).of_enc_eq
  intro p
  simp [frontierThinPairStream]

theorem frontierThinPairRecord_eq (n m : ℕ) (source : List Bool) (e f : Fin m) :
    frontierThinPairRecord (n, m, source) e.val f.val =
      rawSourceThinEncodeRecord (rawSourceThinPairPayload (rawSourceBitsOfList n m source) (e, f)) := by
  have hrow (i : Fin m) :
      frontierSourceRowWord (n, m, source) i.val ++ rawSourceRowCellBits .endMarker =
        rawSourceThinTerminatedRow (rawSourceBitsOfList n m source) i := by
    rw [frontierSourceRowWord_eq]
    simp [rawSourceThinTerminatedRow, rawSourceRowBinaryWord, rawSourceRowWordFromList,
      rawSourceRowWord, rawSourceBitsOfList, sourceVarBit, sourceEquationRhs]
  simp [frontierThinPairRecord, rawSourceThinPairPayload, hrow]

theorem frontierThinPairStream_eq (n m : ℕ) (source : List Bool) :
    frontierThinPairStream (n, m, source) =
      rawSourceThinPairStreamInput (rawSourceBitsOfList n m source) := by
  cases m with
  | zero => rfl
  | succ m =>
      have htop : rawSourceThinEncodeRecord
          (rawSourceThinPairPayload (rawSourceBitsOfList n (m + 1) source) (Fin.last m, Fin.last m)) =
            [true, false] := by
        simp [rawSourceThinPairPayload, rawSourceThinEncodeRecord, ForMathlib.DelimitedBitStream.encodeRecord]
      simp only [frontierThinPairStream, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel,
        rawSourceThinPairStreamInput, rawSourceThinIndexPairs, List.flatMap_cons,
        List.flatMap_append, List.flatMap_assoc, List.flatMap_map, ← sourceFinList_map_val,
        htop, ← frontierThinPairRecord_eq, Fin.val_castSucc, Fin.val_last, List.append_assoc]

theorem frontierThinPairStream_length (n m : ℕ) (source : List Bool) :
    (frontierThinPairStream (n, m, source)).length = 2 * (m * m) + 12 * (n + 2) * (m * m - m) := by
  rw [frontierThinPairStream_eq, rawSourceThinPairStreamInput_length]

/-- Compile a binary source wire, rejecting malformed source framing. -/
def frontierThinPairStreamInput (word : List Bool) : Option (List Bool) :=
  let parsed := frontierSourceParse word
  if parsed.1 then some (frontierThinPairStream parsed.2) else none

theorem frontierThinPairStreamInput_computableInPolyTime :
    ComputableInPolyTime frontierThinPairStreamInput encBits (encOption encBits) := by
  have hp := frontierSourceParse_computableInPolyTime
  exact hp.fst'.ite
    ((optionSome encBits).comp (frontierThinPairStream_computableInPolyTime.comp hp.snd'))
    (const none)

/-- The emitted stream and the one-pass reader agree with the existing
Frontier thinness check on every input word, including framing failure. -/
theorem frontierThinPairStreamInput_verdict (word : List Bool) :
    (frontierThinPairStreamInput word).map rawSourceThinStreamVerdict =
      (rawSourceThinDecodeInput word).map frontierSourcePairwiseThin := by
  unfold frontierThinPairStreamInput
  rw [rawSourceThinDecodeInput_eq_frontier]
  obtain ⟨ok, n, m, source⟩ := frontierSourceParse word
  cases ok <;> simp [frontierThinPairStream_eq, rawSourceThinStreamVerdict_sourceBits,
    frontierSourcePairwiseThin_eq]

end

end UniqueGames.KMS.ComputationalEncoding
