import PCP.MRTwoQuery.Encoded.Proof

/-!
# Frontier evaluation of labels read from a raw proof

The reflection lemmas identify the tuple-node encoding and the field words read by the
verifier with the points and values of the induced global assignments.
-/

namespace PCP.MRTwoQuery
open PCP.HarshaSudan.BinaryPolynomial
attribute [local irreducible] readerLowerWord readerFieldEquiv

theorem frontierReaderTuplePoint_reflect (scale : List Bool → ℕ) (source : List Bool) (k : ℕ)
    [DecidableEq (ReaderField (scale source))] (j : Fin k) :
    let w := readerFieldDegree (scale source)
    let zero := List.replicate w false
    Cslib.BitString.lowBits w j.val ++ ([true] ++ zero).take w ++ zero ++ zero =
      readerPointEncode (scale source) 4 (section10TupleNodePoint
        (fun h : Fin (k+1) => readerFieldDecode (scale source)
          (Cslib.BitString.lowBits (readerFieldDegree (scale source)) h.val)) j) := by
  let E := readerFieldDegree (scale source)
  let ruler := List.replicate E true
  have hconstant (raw : List Bool) (hraw : raw.length ≤ E) (x : ReaderField (scale source))
      (hx : readerFieldDecode (scale source) raw=x) :
      frontierReaderPad ruler.length raw=readerFieldEncode (scale source) x := by
    have hl : (frontierReaderPad ruler.length raw).length=readerFieldDegree (scale source) := by
      simp only [frontierReaderPad_length,ruler,List.length_replicate,E]
    calc
      _ = readerFieldEncode _ (readerFieldDecode _ _) := (readerFieldEncode_decode _ _ hl).symm
      _ = readerFieldEncode _ (readerFieldDecode _ raw) := by
        unfold readerFieldDecode
        rw [frontierReaderPad_decode ruler.length raw (by simpa only [ruler,List.length_replicate] using hraw)]
      _ = _ := by rw [hx]
  have hone : readerFieldDecode (scale source) [true]=1 := by
    change AdjoinRoot.mk _ (decode [true])=1
    simp [decode,bit]
    rfl
  have hzero : readerFieldDecode (scale source) []=0 := by
    change AdjoinRoot.mk _ (decode [])=0
    simp only [decode,map_zero]
    rfl
  change Cslib.BitString.lowBits E j.val ++ ([true] ++ List.replicate E false).take E ++
    List.replicate E false ++ List.replicate E false = _
  have hpadOne : ([true] ++ List.replicate E false).take E = frontierReaderPad ruler.length [true] := by
    simp only [frontierReaderPad, ruler, List.length_replicate]
  have hpadZero : List.replicate E false = frontierReaderPad ruler.length [] := by
    simp [frontierReaderPad, ruler]
  rw [hpadOne, hpadZero]
  rw [hconstant [true] (by have h := readerFieldDegree_pos (scale source); simp only [List.length_singleton]; exact h) 1 hone,
    hconstant [] (by simp) 0 hzero]
  rw [← readerFieldEncode_decode (scale source) (Cslib.BitString.lowBits E j.val) (Cslib.BitString.length_lowBits _ _)]
  simp only [readerPointEncode,List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,List.append_nil]
  change (readerFieldEncode (scale source) (readerFieldDecode (scale source) (Cslib.BitString.lowBits E j.val)) ++
    readerFieldEncode (scale source) 1 ++ readerFieldEncode (scale source) 0 ++ readerFieldEncode (scale source) 0) =
    readerFieldEncode (scale source) (readerFieldDecode (scale source) (Cslib.BitString.lowBits E j.val)) ++
      (readerFieldEncode (scale source) 1 ++ (readerFieldEncode (scale source) 0 ++ readerFieldEncode (scale source) 0))
  simp only [List.append_assoc]

/-- Evaluate the left polynomial stored at a numbered proof block. -/
def frontierReaderLeftValue (scale degree : List Bool → ℕ)
    (p : List Bool × (ℕ × (List Bool × List Bool))) : List Bool :=
  frontierReaderLabelEval scale degree (p.1,p.2.2.1,
    frontierReaderLeftProof scale degree (p.1,p.2.1,p.2.2.2))

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem frontierReaderLeftValue_computableInPolyTime {scale degree : List Bool → ℕ}
    (hs : ComputableInPolyTime scale encBits encUnary)
    (hd : ComputableInPolyTime degree encBits encUnary) :
    ComputableInPolyTime (frontierReaderLeftValue scale degree)
      (encPair encBits (encPair encUnary (encPair encBits encBits))) encBits := by
  let args := encPair encBits encBits
  have hx := fst encBits (encPair encUnary args)
  have hp := snd encBits (encPair encUnary args)
  have hi := (fst encUnary args).comp hp
  have ha := (snd encUnary args).comp hp
  have hc := (fst encBits encBits).comp ha
  have hb := (snd encBits encBits).comp ha
  have hread := (frontierReaderLeftProof_computableInPolyTime hs hd).comp (hx.prod (hi.prod hb))
  exact (frontierReaderLabelEval_computableInPolyTime hs hd).comp (hx.prod (hc.prod hread))

theorem frontierReaderLeftValue_reflect (scale count tapes degree : List Bool → ℕ)
    (source proof : List Bool) (k d : ℕ) (hd : (k+1)*d ≤ degree source)
    [DecidableEq (ReaderField (scale source))]
    (a : Section10Left (ReaderField (scale source))
      (readerGridDimension (scale source) (count source)) (tapes source))
    (point : Fin 4 → ReaderField (scale source)) :
    frontierReaderLeftValue scale degree
      (source,((readerLeftNumber (scale source) _ (tapes source)) a).val,
        readerPointEncode (scale source) 4 point,proof) =
      readerFieldEncode (scale source)
        ((readerProofLeft (scale source) _ (tapes source) k d (degree source) hd proof a).1 point) := by
  simp only [frontierReaderLeftValue, readerPointEncode]
  rw [frontierReaderLabelEval_reflect]
  rfl

theorem frontierReaderRightProof_reflect (scale count tapes degree : List Bool → ℕ)
    (source proof : List Bool) [DecidableEq (ReaderField (scale source))]
    (point : Fin (readerGridDimension (scale source) (count source)) → ReaderField (scale source)) :
    frontierReaderRightProof scale count tapes degree
      (source,((readerPointNumber (scale source) _) point).val,proof) =
      readerFieldEncode (scale source) (fieldValueOfDecoded
        (readerProofRight (scale source) _ (tapes source) (degree source) proof point)) := by
  let w := readerFieldDegree (scale source)
  let raw := (proof.drop (readerLeftCount (tapes source) (scale source) (count source) *
    ((degree source+1)^4*w) + ((readerPointNumber (scale source) _) point).val*w)).take w
  let ruler := List.replicate w true
  have hpad : frontierReaderRightProof scale count tapes degree
      (source,((readerPointNumber (scale source) _) point).val,proof) = frontierReaderPad ruler.length raw := by
    simp only [frontierReaderRightProof, frontierReaderPad, ruler, raw, w, List.length_replicate]
  rw [hpad]
  have hlen : (frontierReaderPad ruler.length raw).length = readerFieldDegree (scale source) := by
    simp only [frontierReaderPad_length, ruler, List.length_replicate, w]
  calc
    _ = readerFieldEncode (scale source) (readerFieldDecode (scale source) (frontierReaderPad ruler.length raw)) :=
      (readerFieldEncode_decode _ _ hlen).symm
    _ = _ := by
      congr 1
      simp only [readerProofRight, fieldValueOfDecoded_fieldValueDecoded]
      unfold readerFieldDecode
      rw [frontierReaderPad_decode _ _ (by simp [raw, ruler])]
      rfl

end PCP.MRTwoQuery
